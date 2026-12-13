#include <algorithm>
#include <cmath>
#include <cstring>
using u128 = __uint128_t;
constexpr int P = 998;
struct Item {
  u128 size;
  double gain, ratio;
  int j;
};
struct Search {
  Item arr[P];
  int n = 0, vis = 0, limit;
  double best, scale;
  int path[P] = {}, sol[P] = {};
  u128 cap;
  void add(int j, u128 sz, double v) {
    if (sz > cap || v <= (n ? arr[n - 1].gain : 0.) + 2.e-15)
      return;
    if (n && arr[n - 1].size == sz)
      n--;
    arr[n++] = {sz, v, v * (scale / double(sz)), j};
  }
  void go(int l, u128 rem, double s) {
    if (++vis > limit)
      return;
    if (s > best) {
      best = s;
      memcpy(sol, path, sizeof(int) * n);
    }
    for (int h = l; h < n; h++) {
      Item p = arr[h];
      if (vis > limit || s + (double(rem) / scale) * p.ratio <= best + 3.e-15)
        return;
      if (rem < p.size)
        continue;
      int cnt = int(rem / p.size);
      for (int i = cnt; i > 0; i--) {
        path[h] = i;
        go(h + 1, rem - i * p.size, s + i * p.gain);
      }
      path[h] = 0;
    }
  }
};
extern "C" void all(int T, int limit, double scale, const u128 *b,
                    const u128 *aux, const int *ks, const int *anchors,
                    const double *w, const double *ds, const double *cs,
                    double thresh, double *obs, int *paths, int *vs) {
  for (int t = 0; t < T; t++) {
    const double *wt = w + P * t;
    double rho = ds[t];
    int k = ks[t], a = anchors[t];
    for (int h = 0; h < 2; h++) {
      int q = 2 * t + h;
      Search s;
      s.cap = h ? aux[t * 3 + 1] - 1 : b[0] - 1;
      s.limit = (t < 1022) ? 300 : limit;
      s.scale = scale;
      double init = h ? 1 + rho * cs[t] : rho;
      s.best = std::max(0., thresh - init - 1.e-13);
      for (int j = 983; j >= (h ? std::max(k, 2) : 2); j--) {
        if (k == j && k <= 342) {
          if (h || b[j] < aux[t * 3])
            s.add(985, b[j], wt[985] - rho * double(b[j]) / scale);
          if (!h)
            s.add(986, aux[t * 3], wt[986] - rho * double(aux[t * 3]) / scale);
        } else {
          s.add(j, b[j], wt[j] - rho * double(b[j]) / scale);
          if (!h && j == a)
            s.add(987, aux[t * 3 + 2],
                  wt[987] - rho * double(aux[t * 3 + 2]) / scale);
        }
      }
      if (!h)
        s.add(1, b[1], wt[1] - .5 * rho);
      if(!h && wt[988]>0)
        for (int z=988; z<998; ++z) s.add(z,b[z-4],wt[z]-rho*double(b[z-4])/scale);
      std::sort(s.arr, s.arr + s.n,
                [](Item a, Item b) { return a.ratio > b.ratio; });
      s.go(0, s.cap, 0.);
      double actual = 0;
      for (int i = 0; i < s.n; i++)
        if (s.sol[i]) {
          paths[q * P + s.arr[i].j] = s.sol[i];
          actual += s.arr[i].gain * s.sol[i];
        }
      obs[q] = init + actual;
      vs[q] = s.vis;
    }
  }
}

extern "C" void grow(int limit, double scale, const u128 *b, const double *wt,
   double rho, double threshold, int *paths, double *vals, const int start, const int end) {
  for (int a=start;a<end;a++) {
    Search s;
    s.cap=b[1]-b[a]-1;
    s.limit=limit;
    s.scale=scale;
    double init=1+rho*double(s.cap+1)/scale+wt[a];
    s.best=std::max(0.,threshold-init-1.e-12);
    for(int j=983;j>=2;j--) if (a!=j || j>=343)
      s.add(j,b[j],wt[j]-rho*double(b[j])/scale);
    std::sort(s.arr,s.arr+s.n,[](Item a,Item b){return a.ratio>b.ratio;});
    int *path=paths+(a-start)*P;
    path[a]=1;
    s.go(0,s.cap,0.);
    double actual=0;
    for(int i=0;i<s.n;i++) if (s.sol[i]){
      path[s.arr[i].j]+=s.sol[i];
      actual+=s.arr[i].gain*s.sol[i];
    }
    vals[a-start]=init+actual;
  }
}
