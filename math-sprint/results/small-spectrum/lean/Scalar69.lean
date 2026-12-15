module
public import Std

/-! Scalar profile computation for the 69-cell obstruction. -/
@[expose] public section
namespace Scalar69

structure Layer where
  lost : Nat
  x : Nat
  y : Nat
  d : Nat
  r : Nat
  deriving BEq, Repr

def box (a b : Nat) : Layer := ⟨0,a,b,0,0⟩

def layers (a b : Nat) : List Layer :=
  (List.range' 1 a).flatMap fun x =>
  (List.range' 1 b).flatMap fun y =>
  (List.range 7).flatMap fun d =>
  let hi := d * min d (min (x-1) (y-1))
  (List.range ((hi+2-d)/2)).filterMap fun i =>
    let r := d+2*i
    let lost := a*b-x*y+d+i
    if lost>0 && lost+d≤9 && lost<a*b then some ⟨lost,x,y,d,r⟩ else none

def span (u v : Layer) : Nat :=
  let P := 2*u.x*u.y-u.r
  let Q := 2*v.x*v.y-v.r
  let B := if u.r==0 || v.r==0 then
     v.x*(u.y-v.y)+v.y*(u.x-v.x)+v.r
    else (u.x-v.x)+(u.y-v.y)
  let b := if (Q+B)*(Q+B)<P*Q then B+1 else B
  3*v.d + (P-Q) + b

structure Record where
  tip : Layer
  lost : Nat
  cost : Nat
  exactCost : Bool
  deriving Repr

def start (a b : Nat) : Record := ⟨box a b,0,0,true⟩

-- Inspect all earlier levels as possible starting points of a chord.
def bound (v : Layer) (total : Nat) : List Record → Nat → Nat
  | [], _ => 0
  | p::ps, j =>
    let c := p.cost + j * span p.tip v - 6*(j*v.lost-(total-p.lost))
    max c (bound v total ps (j+1))

def next (p : Record) (prev : List Record) (v : Layer) : Option Record :=
  let u := p.tip
  if v.x>u.x || v.y>u.y || v.lost<u.lost ||
      (v.lost==u.lost && !(v==u)) then none
  else
    let added := p.lost+v.lost
    let strict := p.lost==1 && u.d==1 && v.d==0 && u.x+u.y==v.x+v.y+1
    let c := max (p.cost + span u v + (if strict then 1 else 0))
                 (bound v added prev 2)
    if c>19 then none else some ⟨v,added,c,p.exactCost && (u.lost==0 || u==v)⟩

def search (grid : List Layer) (p : Record) (prev : List Record) : Nat → List Record
  | 0 => [p]
  | fuel+1 => p :: grid.flatMap fun v =>
    match next p prev v with
    | none => []
    | some q => search grid q (p::prev) fuel

def caps (a b : Nat) := search (layers a b) (start a b) [] 6

def impossible (a b : Nat) (left right : Record) : Bool :=
  let cost := left.cost+right.cost
  cost>19 || (List.range (1+(19-cost)/6)).all fun k =>
    let S := left.lost+right.lost+k
    S<4 || (69+S)%(a*b) != 0 || 69+S<a*b*b ||
      (left.exactCost && right.exactCost && cost+6*k != 19)

def test (a b : Nat) : Bool :=
  let choices := caps a b
  choices.all fun p => choices.all fun q => impossible a b p q

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000


-- For a two-by-two base the four column lengths give the exact cost.
def four (x y z w : Nat) : Nat :=
  let s := x+y+z+w
  let pairs := max x y + max x z + max y w + max z w
  max (x+w) (y+z) + 6*max (max x y) (max z w) + 3*pairs - 5*s

def columns : List (Nat × Nat) :=
  (List.range 7).flatMap fun x =>
  (List.range 7).flatMap fun y =>
  (List.range 7).flatMap fun z =>
  (List.range 7).filterMap fun w =>
    let c := four x y z w
    if min (min x y) (min z w)==0 && c≤19 then some (4*max (max x y) (max z w)-(x+y+z+w),c)
    else none

def test22 : Bool :=
  columns.all fun p => columns.all fun q => (List.range 4).all fun k =>
    p.2+q.2+6*k != 19 || (69+p.1+q.1+k)%4 != 0

def allTests : Bool :=
  test22 && (List.range' 2 4).all fun a =>
    (List.range' 3 5).all fun b => b<a || a*b*b>126 || test a b

theorem checked : allTests = true := by decide +kernel

end Scalar69
