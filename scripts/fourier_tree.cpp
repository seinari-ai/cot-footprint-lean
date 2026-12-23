// Copyright (c) 2026 Seinari.
// Authors: Talya Klinger

// Max over ALL k-local adaptive decision trees (any leaves) of sum_L (sum_{x in L} chi_T(x))^2, for
// the specified T. Claim tested: <= 4^n * 2^{-ceil(|T|/k)}.  n<=4 (all 2^16 subsets).
#include <bits/stdc++.h>
using namespace std;
int main(int argc, char **argv) {
  if (argc < 3 || atoi(argv[1]) < 1 || atoi(argv[1]) > 4 || atoi(argv[2]) < 1 || atoi(argv[2]) > 4)
    return 2;
  int n = atoi(argv[1]), k = atoi(argv[2]);
  int Tm = argc > 3 ? atoi(argv[3]) : (1 << n) - 1;
  int N = 1 << n;
  long FULL = (1L << N) - 1;
  vector<vector<unsigned>> PAT;
  for (int s = 0; s < N; s++)
    if (__builtin_popcount(s) == min(k, n)) {
      vector<int> S;
      for (int i = 0; i < n; i++)
        if (s >> i & 1)
          S.push_back(i);
      vector<unsigned> pm(1 << S.size(), 0);
      for (int x = 0; x < N; x++) {
        int p = 0;
        for (size_t j = 0; j < S.size(); j++)
          p |= ((x >> S[j]) & 1) << j;
        pm[p] |= 1u << x;
      }
      PAT.push_back(pm);
    }
  unsigned POS = 0;
  for (int x = 0; x < N; x++)
    if (!(__builtin_popcount(x & Tm) & 1))
      POS |= 1u << x;
  vector<long> order(FULL + 1);
  iota(order.begin(), order.end(), 0);
  stable_sort(order.begin(), order.end(),
              [](long a, long b) { return __builtin_popcount(a) < __builtin_popcount(b); });
  vector<long> V(FULL + 1, 0);
  for (long A : order) {
    long s = __builtin_popcount(A & POS) - __builtin_popcount(A & ~POS);
    long best = s * s;
    for (auto &pm : PAT) {
      vector<unsigned> g;
      for (auto m : pm)
        if (m & A)
          g.push_back(m & A);
      int G = g.size();
      if (G < 2)
        continue;
      for (int mask = 1; mask < (1 << (G - 1)); mask++) {
        unsigned p1 = 0;
        for (int j = 0; j < G - 1; j++)
          if (mask >> j & 1)
            p1 |= g[j + 1];
        unsigned p0 = A & ~p1;
        best = max(best, V[p1] + V[p0]);
      }
    }
    V[A] = best;
  }
  int t = __builtin_popcount(Tm);
  long bound = 1L << (2 * n - (t + k - 1) / k);
  if (V[FULL] != bound)
    return 1;
  printf("n=%d k=%d |T|=%d  max sum (count)^2 = %ld   4^n 2^-ceil(|T|/k) = %g\n", n, k, t, V[FULL],
         pow(4, n) / pow(2, (t + k - 1) / k));
}
