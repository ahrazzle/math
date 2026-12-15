module

import PolycubeVolumes

open PolycubeVolumes

/-- Restatement of the projection estimate using explicit sets of missing triples. -/
theorem checked_projection (C : Finset (ℤ × ℤ × ℤ))
    (hc : ∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen
      (fun u v : ℤ × ℤ × ℤ => u ∈ C ∧ v ∈ C ∧
        (u.1-v.1).natAbs + (u.2.1-v.2.1).natAbs + (u.2.2-v.2.2).natAbs = 1) p q) :
    ((C.image Prod.fst).filter (fun x =>
      (C.filter fun p => p.1 = x).image Prod.snd ≠ C.image Prod.snd)).card ≤
      ((C.biUnion fun p => (C.filter fun q =>
        p.2.1 = q.2.1).image fun q => (p.1, q.2)) \ C).card +
      ((C.biUnion fun p => (C.filter fun q =>
        p.2.2 = q.2.2).image fun q => (p.1, q.2)) \ C).card :=
  projection_bound hc

#print axioms checked_projection
#print axioms PolycubeVolumes.projection_bound
#print axioms PolycubeVolumes.at_most_two
#print axioms PolycubeVolumes.exists_full_layer
