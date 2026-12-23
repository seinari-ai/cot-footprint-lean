// Copyright (c) 2026 Seinari.
// Authors: Talya Klinger

// Branch-and-bound search for a parity reader with entropy below a target (double precision).
// Mode 0: constant parity at leaves; mode 1: an additional k-local answer step.
// Restricting all but f free coordinates gives a smaller parity problem: conditioning on
// the other coordinates can only reduce entropy. Wlow uses the edge bound except where
// the ceiling is known from smaller cases (see README).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n, k, mode, W;
double target;
vector<double> Wlow;
struct M {
  u64 w[4];
  bool operator==(const M &o) const { return memcmp(w, o.w, sizeof w) == 0; }
  bool operator<(const M &o) const {
    for (int i = 3; i >= 0; i--)
      if (w[i] != o.w[i])
        return w[i] < o.w[i];
    return false;
  }
};
struct Hh {
  size_t operator()(const M &m) const {
    u64 h = 1469598103934665603ULL;
    for (int i = 0; i < 4; i++) {
      h ^= m.w[i];
      h *= 1099511628211ULL;
      h ^= h >> 29;
    }
    return h;
  }
};
static inline M AND(const M &a, const M &b) {
  M r;
  for (int i = 0; i < 4; i++)
    r.w[i] = a.w[i] & b.w[i];
  return r;
}
static inline M ANDN(const M &a, const M &b) {
  M r;
  for (int i = 0; i < 4; i++)
    r.w[i] = a.w[i] & ~b.w[i];
  return r;
}
static inline M OR(const M &a, const M &b) {
  M r;
  for (int i = 0; i < 4; i++)
    r.w[i] = a.w[i] | b.w[i];
  return r;
}
static inline int POP(const M &a) {
  int c = 0;
  for (int i = 0; i < 4; i++)
    c += __builtin_popcountll(a.w[i]);
  return c;
}
static inline bool ZERO(const M &a) { return (a.w[0] | a.w[1] | a.w[2] | a.w[3]) == 0; }
static inline bool BIT(const M &a, int x) { return a.w[x >> 6] >> (x & 63) & 1; }
M EVEN, ODD, FULL;
vector<vector<M>> PAT;
static const u64 LM[6] = {0x5555555555555555ULL, 0x3333333333333333ULL, 0x0F0F0F0F0F0F0F0FULL,
                          0x00FF00FF00FF00FFULL, 0x0000FFFF0000FFFFULL, 0x00000000FFFFFFFFULL};
static inline M translate(M a, int t) {
  for (int i = 0; i < n; i++)
    if (t >> i & 1) {
      if (i < 6) {
        int s = 1 << i;
        for (int w = 0; w < W; w++) {
          u64 x = a.w[w];
          a.w[w] = ((x & LM[i]) << s) | ((x >> s) & LM[i]);
        }
      } else {
        int s = 1 << (i - 6);
        for (int w = 0; w < W; w++)
          if (!(w & s))
            swap(a.w[w], a.w[w | s]);
      }
    }
  return a;
}
M permuteCoords(const M &a, const int *perm) {
  M r = {};
  for (int x = 0; x < (1 << n); x++)
    if (BIT(a, x)) {
      int y = 0;
      for (int i = 0; i < n; i++)
        if (x >> i & 1)
          y |= 1 << perm[i];
      r.w[y >> 6] |= 1ULL << (y & 63);
    }
  return r;
}
M canon(const M &a) {
  M best;
  bool have = false;
  for (int x = 0; x < (1 << n); x++)
    if (BIT(a, x)) {
      M r = translate(a, x);
      // invariant-sorted coordinate order (deterministic; ties keep index order) -> partial
      // canonical form
      int cnt[8] = {0};
      for (int y = 0; y < (1 << n); y++)
        if (BIT(r, y))
          for (int i = 0; i < n; i++)
            cnt[i] += (y >> i) & 1;
      int ord[8];
      for (int i = 0; i < n; i++)
        ord[i] = i;
      stable_sort(ord, ord + n, [&](int p, int q) { return cnt[p] < cnt[q]; });
      int perm[8];
      for (int pos = 0; pos < n; pos++)
        perm[ord[pos]] = pos;
      M rr = permuteCoords(r, perm);
      if (!have || rr < best) {
        best = rr;
        have = true;
      }
    }
  return best;
}
int freecount(const M &a) { // coordinates i such that A is invariant under flipping x_i
  int f = 0;
  for (int i = 0; i < n; i++) {
    if (translate(a, 1 << i) == a)
      f++;
  }
  return f;
}
bool terminal(const M &a) {
  if (mode == 0)
    return ZERO(AND(a, EVEN)) || ZERO(AND(a, ODD));
  for (auto &P : PAT) {
    bool ok = true;
    for (auto &pm : P) {
      M g = AND(a, pm);
      if (!ZERO(AND(g, EVEN)) && !ZERO(AND(g, ODD))) {
        ok = false;
        break;
      }
    }
    if (ok)
      return true;
  }
  return false;
}
struct E {
  double v;
  bool exact;
};
unordered_map<M, E, Hh> memo;
long long nodes = 0;
// A nonterminal state needs a nonconstant split, costing at least 1/|A| bits.
double LB(const M &a) {
  if (terminal(a))
    return 0;
  int f = freecount(a);
  double lb = (f < n) ? Wlow[f] : 0;
  return max(lb, 1.0 / POP(a));
}
// returns exact value if < budget, otherwise a lower bound >= budget
bool ROOTSYM = true;
double V(const M &a, double budget) {
  if (terminal(a))
    return 0;
  M key = canon(a);
  auto it = memo.find(key);
  if (it != memo.end()) {
    if (it->second.exact || it->second.v >= budget)
      return it->second.v;
  }
  if (memo.size() > 25000000) {
    fprintf(stderr, "memo cleared\n");
    memo.clear();
  }
  nodes++;
  if ((nodes & 0xFFFFF) == 0)
    fprintf(stderr, "nodes=%lld memo=%zu\n", nodes, memo.size());
  double size = POP(a);
  double best = budget;
  bool found = false;
  bool isroot = ROOTSYM && (a == FULL);
  for (size_t pi = 0; pi < PAT.size(); pi++) {
    auto &P = PAT[pi];
    if (isroot && pi > 0)
      break; // full cube is symmetric under coordinate permutations: S={0..k-1} WLOG
    vector<M> g;
    for (auto &pm : P) {
      M x = AND(a, pm);
      if (!ZERO(x))
        g.push_back(x);
    }
    int G = g.size();
    if (G < 2)
      continue;
    for (int mask = 1; mask < (1 << (G - 1)); mask++) {
      M p1 = {};
      for (int j = 0; j < G - 1; j++)
        if (mask >> j & 1)
          p1 = OR(p1, g[j + 1]);
      M p0 = ANDN(a, p1);
      double q1 = POP(p1) / size, q0 = 1 - q1;
      double h = -(q1 * log2(q1) + q0 * log2(q0));
      if (h >= best - 1e-10)
        continue;
      double l0 = LB(p0), l1 = LB(p1);
      if (h + q0 * l0 + q1 * l1 >= best - 1e-10)
        continue;
      // evaluate the child with larger weight first
      double v0, v1;
      if (q0 >= q1) {
        v0 = V(p0, (best - h - q1 * l1) / q0);
        if (h + q0 * v0 + q1 * l1 >= best - 1e-10)
          continue;
        v1 = V(p1, (best - h - q0 * v0) / q1);
      } else {
        v1 = V(p1, (best - h - q0 * l0) / q1);
        if (h + q1 * v1 + q0 * l0 >= best - 1e-10)
          continue;
        v0 = V(p0, (best - h - q1 * v1) / q0);
      }
      double c = h + q0 * v0 + q1 * v1;
      if (c < best - 1e-10) {
        best = c;
        found = true;
      }
    }
  }
  E e;
  if (found) {
    e = {best, true};
  } else {
    e = {budget, false};
  }
  auto it2 = memo.find(key);
  if (it2 == memo.end() || e.exact || e.v > it2->second.v)
    memo[key] = e;
  return best;
}
int main(int argc, char **argv) {
  if (argc != 5 || atoi(argv[1]) < 1 || atoi(argv[1]) > 8 || atoi(argv[2]) < 1 ||
      atoi(argv[2]) > 3 || (atoi(argv[3]) != 0 && atoi(argv[3]) != 1))
    return 2;
  n = atoi(argv[1]);
  k = atoi(argv[2]);
  mode = atoi(argv[3]);
  target = atof(argv[4]);
  W = ((1 << n) + 63) / 64;
  Wlow.assign(n + 1, 0);
  for (int f = 1; f < n; ++f) {
    // k=2: DP through f=5, edge bound at f=6. For a final read and f<=2k,
    // use the single-transcript bound. With no final read, f<=k needs one bit.
    bool ceiling = (k == 2 && f <= 5) || f <= k || (mode && f <= 2 * k);
    double bits = ceiling ? double((f + k - 1) / k) : double(f) / k;
    Wlow[f] = max(0.0, bits - mode);
  }
  EVEN = ODD = FULL = M{};
  for (int x = 0; x < (1 << n); x++) {
    M &t = (__builtin_popcount(x) & 1) ? ODD : EVEN;
    t.w[x >> 6] |= 1ULL << (x & 63);
    FULL.w[x >> 6] |= 1ULL << (x & 63);
  }
  int kk = min(k, n);
  for (int s = 0; s < (1 << n); s++)
    if (__builtin_popcount(s) == kk) {
      vector<int> S;
      for (int i = 0; i < n; i++)
        if (s >> i & 1)
          S.push_back(i);
      vector<M> pm(1 << kk, M{});
      for (int x = 0; x < (1 << n); x++) {
        int p = 0;
        for (int j = 0; j < kk; j++)
          p |= ((x >> S[j]) & 1) << j;
        pm[p].w[x >> 6] |= 1ULL << (x & 63);
      }
      PAT.push_back(pm);
    }
  auto t0 = chrono::steady_clock::now();
  double v = V(FULL, target);
  double secs = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  int m = (n + k - 1) / k;
  int conj = mode == 0 ? m : m - 1;
  printf("{\"n\":%d,\"k\":%d,\"final_read\":%d,\"target\":%.6f,\"result\":%.9f,\"scheme_below_"
         "target_exists\":%s,\"conjectured\":%d,\"expanded\":%lld,\"memo\":%zu,\"secs\":%.1f}\n",
         n, k, mode, target, v, v < target ? "true" : "false", conj, nodes, memo.size(), secs);
}
