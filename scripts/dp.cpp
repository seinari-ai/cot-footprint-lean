// Copyright (c) 2026 Seinari.
// Authors: Talya Klinger

// Exact minimum transcript entropy over ALL deterministic adaptive k-local CoT schemes.
// State A = set of inputs consistent with transcript prefix (bitmask over {0,1}^n).
// Query = (S with |S|=min(k,n), binary f on x_S). Multi-bit tokens (B>1) are emulated exactly by
// consecutive binary queries on the same S (chain rule), so the optimum is independent of B.
// mode 0: transcript must determine parity (no final read).  mode 1: answer may read k more bits.
// obj 0: Shannon entropy H(C) (min).  obj 1: collision probability sum P(leaf)^2 (max) -> Renyi-2.
// Symmetry: memo key canonicalised under translations x->x^a (a in A) and all coordinate perms.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n, k, mode, obj, W; // W = number of 64-bit words
struct M {
  u64 w[4];
  bool operator==(const M &o) const { return memcmp(w, o.w, sizeof w) == 0; }
  bool operator<(const M &o) const {
    for (int i = W - 1; i >= 0; i--)
      if (w[i] != o.w[i])
        return w[i] < o.w[i];
    return false;
  }
};
struct H {
  size_t operator()(const M &m) const {
    u64 h = 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 4; i++) {
      h ^= m.w[i] + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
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
M EVEN, ODD, FULL;
vector<vector<int>> Ss;
vector<vector<M>> PAT;     // PAT[s][p]
vector<vector<int>> perms; // point maps for coordinate permutations
int CANON_PERMS = 1;
static inline M translate(M a, int t) { // x -> x^t, via delta swaps
  static const u64 LM[6] = {0x5555555555555555ULL, 0x3333333333333333ULL, 0x0F0F0F0F0F0F0F0FULL,
                            0x00FF00FF00FF00FFULL, 0x0000FFFF0000FFFFULL, 0x00000000FFFFFFFFULL};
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
M canon(const M &a) {
  M best;
  bool have = false;
  if (!CANON_PERMS) {
    for (int x = 0; x < (1 << n); x++)
      if (a.w[x >> 6] >> (x & 63) & 1) {
        M r = translate(a, x);
        if (!have || r < best) {
          best = r;
          have = true;
        }
      }
    return best;
  }
  vector<int> pts;
  for (int x = 0; x < (1 << n); x++)
    if (a.w[x >> 6] >> (x & 63) & 1)
      pts.push_back(x);
  for (auto &mp : perms) {
    for (int t : pts) {
      M r = {};
      for (int x : pts) {
        int y = mp[x ^ t];
        r.w[y >> 6] |= 1ULL << (y & 63);
      }
      if (!have || r < best) {
        best = r;
        have = true;
      }
    }
  }
  return best;
}
bool terminal(const M &a) {
  if (mode == 0)
    return ZERO(AND(a, EVEN)) || ZERO(AND(a, ODD));
  for (size_t s = 0; s < Ss.size(); s++) {
    bool ok = true;
    for (auto &pm : PAT[s]) {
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
// For Shannon, maximize the product of |L|^|L| over the leaves. Then
// H = n - log2(product)/2^n. For collision maximize the sum of |L|^2.
// Both objectives fit in 192 bits: n<=5 gives product <= 32^32 = 2^160.
// Store three words most significant first so array comparison is numeric.
using Score = array<u64, 3>;
Score product(const Score &a, const Score &b) {
  Score c{};
  for (int i = 0; i < 3; ++i) {
    __uint128_t carry = 0;
    for (int j = 0; j + i < 3; ++j) {
      __uint128_t t = __uint128_t(a[2 - i]) * b[2 - j] + c[2 - i - j] + carry;
      c[2 - i - j] = u64(t);
      carry = t >> 64;
    }
    assert(carry == 0);
  }
  return c;
}
Score leaf[33];
unordered_map<M, Score, H> memo;
long long nodes = 0;
Score V(const M &a) {
  if (terminal(a))
    return leaf[POP(a)];
  M key = canon(a);
  auto it = memo.find(key);
  if (it != memo.end())
    return it->second;
  nodes++;
  Score best{};
  for (size_t s = 0; s < Ss.size(); s++) {
    vector<M> g;
    for (auto &pm : PAT[s]) {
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
      Score a0 = V(p0), a1 = V(p1);
      Score c = obj == 0 ? product(a0, a1) : Score{0, 0, a0[2] + a1[2]};
      best = max(best, c);
    }
  }
  memo[key] = best;
  return best;
}
int main(int argc, char **argv) {
  if (argc < 4 || atoi(argv[1]) < 1 || atoi(argv[1]) > 5 || atoi(argv[2]) < 1 || atoi(argv[2]) > 3)
    return 2;
  n = atoi(argv[1]);
  k = atoi(argv[2]);
  mode = atoi(argv[3]);
  obj = argc > 4 ? atoi(argv[4]) : 0;
  CANON_PERMS = argc > 5 ? atoi(argv[5]) : (n <= 4);
  W = ((1 << n) + 63) / 64;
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
      Ss.push_back(S);
    }
  for (auto &S : Ss) {
    vector<M> pm(1 << kk, M{});
    for (int x = 0; x < (1 << n); x++) {
      int p = 0;
      for (int j = 0; j < kk; j++)
        p |= ((x >> S[j]) & 1) << j;
      pm[p].w[x >> 6] |= 1ULL << (x & 63);
    }
    PAT.push_back(pm);
  }
  vector<int> pi(n);
  iota(pi.begin(), pi.end(), 0);
  do {
    vector<int> mp(1 << n);
    for (int x = 0; x < (1 << n); x++) {
      int y = 0;
      for (int i = 0; i < n; i++)
        if (x >> i & 1)
          y |= 1 << pi[i];
      mp[x] = y;
    }
    perms.push_back(mp);
  } while (next_permutation(pi.begin(), pi.end()));
  for (u64 i = 1; i <= u64(1 << n); ++i) {
    leaf[i] = {0, 0, 1};
    for (u64 j = 0; j < i; ++j)
      leaf[i] = product(leaf[i], {0, 0, i});
    if (obj)
      leaf[i] = {0, 0, i * i};
  }
  Score optimum = V(FULL);
  int m = (n + k - 1) / k;
  int conj = mode == 0 ? m : m - 1;
  int exponent = obj ? 2 * n - conj : (n - conj) * (1 << n);
  Score predicted{};
  predicted[2 - exponent / 64] = 1ULL << (exponent % 64);
  if (optimum != predicted) {
    fprintf(stderr, "unexpected optimum: 0x%llx%016llx%016llx\n", optimum[0], optimum[1],
            optimum[2]);
    return 1;
  }
  // Decimal display only after the exact check.
  double v = obj ? exp2(-conj) : conj;
  if (obj == 0)
    printf("{\"n\":%d,\"k\":%d,\"final_read\":%d,\"objective\":\"shannon\",\"min_H\":%.9f,"
           "\"conjectured\":%d,\"states\":%lld}\n",
           n, k, mode, v, conj, nodes);
  else
    printf("{\"n\":%d,\"k\":%d,\"final_read\":%d,\"objective\":\"renyi2\",\"max_collision\":%.9f,"
           "\"renyi2_entropy\":%.9f,\"conjectured\":%d,\"states\":%lld}\n",
           n, k, mode, v, -log2(v), conj, nodes);
}
