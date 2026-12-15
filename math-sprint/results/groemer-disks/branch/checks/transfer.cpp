// Exact interval tests for the edge transfers. No floating-point operations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr I D = I(1) << 26, S = I(1) << 32, M = 1000000;
constexpr I loPi = 3141592653 * D / 1000000000,
            hiPi = 3141592654 * D / 1000000000 + 1;
constexpr I root = 17320509 * S / 10000000 + 1;
constexpr I q0 = 1488254 * S / M, q1 = 1488255 * S / M + 1;
constexpr I C = 2605085, t = 2700000 - C;
I dn(W a, I b) {
  if (b <= 0)
    throw runtime_error("bad denominator");
  return I(a / b) - (a % b < 0);
}
I up(W a, I b) { return -dn(-a, b); }
I mul(I x, I y) { return dn(W(x) * y, S); }
I rate(I c, I x) { return dn(W(c) * x, M); }
struct B {
  I l, h;
};
// Lower bounds for the positive and negative signs of A - pi/3, respectively.
I pos(B a) { return (a.l - up(hiPi, 3)) * (S / D); }
I neg(B a) { return (loPi / 3 - a.h) * (S / D); }
struct F {
  I s0, s1, ct;
};
struct Trig {
  I s, c;
};
// Horner evaluation with error margins added in funcs.
Trig trig(I x) {
  I sine = 0, cosine = 0;
  for (int k = 27; k >= 0; k--) {
    if (k % 2)
      sine += (k % 4 == 1 ? S : -S);
    else
      cosine += (k % 4 == 0 ? S : -S);
    if (k) {
      sine = dn(W(sine) * x, k * D);
      cosine = dn(W(cosine) * x, k * D);
    }
  }
  return {sine, cosine};
}
F funcs(B x) {
  auto a = trig(x.l), b = trig(x.h);
  I sl = min(a.s, b.s) - 60,
    sh = 2 * x.l <= hiPi && 2 * x.h >= loPi ? S : max(a.s, b.s) + 60;
  I cl = b.c - 60;
  if (sl <= 0)
    throw runtime_error("sine");
  return {sl, sh, dn(W(cl) * S, cl >= 0 ? b.s + 60 : b.s - 60)};
}
// A negative cotangent needs the larger coefficient.
I term(B x, I cot, I lo = q0, I hi = q1) {
  I k = cot >= 0 ? min(dn(W(x.l) * x.l, 4 * S), lo)
                 : min(up(W(x.h) * x.h, 4 * S), hi);
  return mul(k, cot);
}
I cap(B x, I ct, I k) { return term(x, ct, k * S / M, up(k * S, M)); }
I price(I x) { return min(34 * S / 100, 34 * (x - 2 * S) / 100); }
I ask(I x) { return min(up(34 * S, 100), up(34 * (x - 2 * S), 100)); }
I psmall(I x) { return min(57 * (x - 2 * S) / 100, 3591 * S / 10000); }
constexpr int N = 28;
I tab[N][6]; // argument, p,T,Z,W,s
void readTable() {
  for (int i = 0; i < N; i++)
    for (int j = 0; j <= 5; j++) {
      I &v = tab[i][j];
      if (!(cin >> v) || v < 0 || v > 4500000)
        throw runtime_error("input");
      if (i && j < 5 && v < tab[i - 1][j])
        throw runtime_error("order");
      if (!j && i && v == tab[i - 1][j])
        throw runtime_error("knots");
    }
  for (int i = 0; i < N; i++) {
    if (tab[i][5] < 660000 || tab[i][5] > 1000000 ||
        tab[i][3] * 1000 > 1366 * (tab[i][0] - 2 * M) || tab[i][1] > 1400000 ||
        tab[i][2] > 1400000 || tab[i][3] > 2600000 || tab[i][4] > 2600000)
      throw runtime_error("bounds");
  }
  if (tab[0][0] != 2 * M || tab[N - 1][0] != 4500000)
    throw runtime_error("range");
}
struct Prices {
  I p, T, Z, L, s;
  int index;
};
// Piecewise affine interpolation. x has denominator S, the table uses M.
Prices sample(I x, bool high) {
  int a = 0, b = N - 1;
  while (b - a > 1) {
    int m = (a + b) / 2;
    if (tab[m][0] * S <= M * x)
      a = m;
    else
      b = m;
  }
  I w = tab[b][0] - tab[a][0], v = min(M * x - S * tab[a][0], w * S);
  auto ip = [&](int k) {
    W num = W(tab[a][k]) * w * S + W(v) * (tab[b][k] - tab[a][k]);
    return high ? up(num, M * w) : dn(num, M * w);
  };
  return {ip(1), ip(2), ip(3), ip(4), ip(5), a};
}
using Box = array<B, 4>;
I visits = 0;
int mode;
// Coordinates A, X, Y and 2/(shortest length). m identifies a shortest side.
bool check(const Box &z, int m) {
  F f[3];
  B l[3];
  for (int i = 0; i < 3; i++)
    f[i] = funcs(z[i]);
  I r0 = z[3].l, r1 = z[3].h;
  for (int i = 0; i < 3; i++) {
    if (i == m)
      l[i] = {2 * S * D / r1, up(2 * S * D, r0)};
    else
      l[i] = {max(2 * S, dn(W(2 * S * D) * f[i].s0, r1 * f[m].s1)),
              up(W(2 * S * D) * f[i].s1, r0 * f[m].s0)};
    if (l[i].l > l[i].h)
      return true;
    // Only the clipped lengths enter prices and capped coefficients.
    l[i].h = min(l[i].h, 9 * S / 2);
    l[i].l = min(l[i].l, 9 * S / 2);
  }
  B a = l[0], x = l[1], y = l[2], A = z[0], Y = z[2];
  if (max({a.h, x.h, y.h}) * 1000 <= 2005 * S)
    return true;
  I ca = f[0].ct, cx = f[1].ct, cy = f[2].ct;
  I L = term(a, ca), R = term(y, cy) - root, Q = L + term(x, cx) + R;
  // Later strips, root estimates and two choices for each incidence on a last
  // I.
  if (mode == 0) {
    if (Q + price(a.l) + rate(1022000, neg(A)) < 0)
      return false;
    if (Q - ask(a.h) + rate(1022000, pos(A)) < 0)
      return false;
    // Pass a price between successive neutral strips.
    I bridge = term(a, ca, 2 * S, 2 * S) + term(x, cx) + R;
    I zmin =
        min({108 * (a.l - 2 * S) / 100, (4 * a.l + S) / 10, 154 * S / 100});
    I zmax = min(
        {up(108 * (a.h - 2 * S), 100), up(4 * a.h + S, 10), up(154 * S, 100)});
    auto pmax = [](I v) {
      return min(up(57 * (v - 2 * S), 100), up(3591 * S, 10000));
    };
    if (bridge + rate(1960000, neg(A)) + zmin < pmax(x.h) + pmax(y.h) ||
        bridge + rate(1960000, pos(A)) + psmall(x.l) + psmall(y.l) < zmax)
      return false;
    // Strip at the exterior. X is opposite x. Marking Y selects the radial side
    // x.
    if (A.l <= up(hiPi, 2)) {
      I Lout = Q + rate(1366000, a.l - 2 * S);
      auto pr = [](I l) {
        return min(up(S * 3591, 10000), up(57 * (l - 2 * S), 100));
      };
      auto Bpr = [](I l) { return min(S / 2, up(36 * (l - 2 * S), 100)); };
      if (Lout + rate(1920000, neg(A)) < pr(x.h) + pr(y.h))
        return false;
      if (Lout + rate(1920000, neg(A)) + rate(1400000, pos(Y)) <
          Bpr(x.h) + pr(y.h))
        return false;
      if (Lout + rate(1022000, neg(A)) + min(I(0), rate(1400000, pos(Y))) +
              min(I(0), rate(1400000, pos(z[1]))) <
          0)
        return false;
    }
    if (Q - ask(a.h) + rate(2422000, pos(A)) + 494 * S / 1000 < 0 ||
        Q - ask(a.h) + rate(1522000, pos(A)) + 156 * S / 1000 < 0)
      return false;
    I T = L - ask(a.h) - root + rate(3320000, pos(A)) +
          rate(700000, (loPi / 3) * (S / D));
    if (T + cx + term(y, cy) + min(S / 2, 36 * (y.l - 2 * S) / 100) < 0 ||
        T + cx + cy + rate(700000, (loPi / 3) * (S / D)) < 0)
      return false;
    I base = L + rate(1960000, pos(A)) - ask(a.h) - root;
    I J = term(x, cx) + psmall(x.l), K = term(y, cy) + psmall(y.l);
    I E = cap(x, cx, 1100000) + 258 * S / 1000,
      H = cap(y, cy, 1100000) + 258 * S / 1000;
    return base + min(J, E) + min(K, H) >= 0;
  }
  // Seven-triangle case. Both signs have the same marked angle correction.
  auto al = sample(a.l, false), ah = sample(a.h, true);
  auto xl = sample(x.l, false), xh = sample(x.h, true), yl = sample(y.l, false),
       yh = sample(y.h, true);
  I V = cap(y, cy, 1720000) - root, G = V + cap(x, cx, 1720000);
  I U = cap(a, ca, 1580000) + G;
  if (U + rate(C, neg(A)) + al.Z - xh.p - yh.p < 0 ||
      U + rate(C, pos(A)) + xl.p + yl.p - ah.Z < 0)
    return false;
  if (U + rate(t, pos(Y)) + rate(C, neg(A)) + al.L - xh.T - yh.p < 0 ||
      U + rate(t, pos(Y)) + rate(C, pos(A)) + xl.T + yl.p - ah.L < 0)
    return false;
  if (U + rate(C - t, neg(A)) + al.Z - xh.T - yh.T < 0)
    return false;
  I H = L - ask(a.h);
  if (H + G + rate(C, pos(A)) + xl.p + yl.p < 0 ||
      H + G + rate(2700000, pos(A)) + xl.T + yl.T < 0)
    return false;
  // The central coefficient s is not monotone. Test interior knots too.
  I k = cx >= 0 ? min(xl.s, xh.s - 1) : max(xh.s, xl.s + 1);
  for (int i = xl.index + 1; i <= xh.index; i++) {
    I s = tab[i][5] * S / M;
    k = cx >= 0 ? min(k, s) : max(k, s + 1);
  }
  return H + V + mul(k, cx) + rate(2700000, pos(A)) + yl.T + 441 * S / 1000 >=
         0;
}
void cover(Box z, int m) {
  I lo = 0, hi = 0;
  for (int i = 0; i < 3; i++) {
    lo += z[i].l;
    hi += z[i].h;
  }
  if (lo > hiPi || hi < loPi)
    return;
  for (int i = 0; i < 3; i++) {
    z[i] = {max(z[i].l, loPi - hi + z[i].h), min(z[i].h, hiPi - lo + z[i].l)};
    if (z[i].l > z[i].h)
      return;
  }
  for (int i = 0; i < 3; i++)
    if (z[i].h < z[m].l)
      return;
  visits++;
  if (check(z, m))
    return;
  I best = 0;
  int idx = -1;
  for (int i = 0; i < 4; i++) {
    I width = (z[i].h - z[i].l) * (i == 3 ? 2 : 1);
    if (width > best) {
      best = width;
      idx = i;
    }
  }
  if (best <= 3) {
    cerr << "Unresolved " << m << " ";
    for (B a : z)
      cerr << a.l << "," << a.h << " ";
    cerr << " visits " << visits << endl;
    exit(1);
  }
  I h = z[idx].h, mid = (z[idx].l + h) / 2;
  z[idx].h = mid;
  cover(z, m);
  z[idx] = {mid, h};
  cover(z, m);
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  readTable();
  mode = stoi(argv[1]);
  if (mode != 0 && mode != 1)
    return 2;
  B a{D / 25, hiPi - 2 * (D / 25)};
  for (int m = 0; m < 3; m++) {
    Box z = {a, a, a, B{4 * D / 9, D}};
    z[m].h = up(hiPi, 3);
    cover(z, m);
    cout << mode << " " << m << " " << visits << endl;
  }
}
