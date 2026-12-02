#include "profile.hpp"

#include <algorithm>
#include <cmath>

namespace fast_profile {

int Profile::locate(double theta) const {
  if (theta < theta_min) {
    return -1;
  }
  const int K = num_pieces();
  if (K == 0 || theta >= theta_zero) {
    return K;
  }
  // last k with lo[k] <= theta
  auto it = std::upper_bound(lo.begin(), lo.end(), theta);
  int k = static_cast<int>(it - lo.begin()) - 1;
  if (k < 0) {
    k = 0;
  }
  return k;
}

double Profile::eval(double theta) const {
  const int k = locate(theta);
  if (k < 0) {
    return std::numeric_limits<double>::infinity();
  }
  if (k >= num_pieces()) {
    return 0.0;
  }
  const double x = theta - lo[k];
  const double val = c0[k] + x * (c1[k] + x * c2[k]);
  return val > 0.0 ? val : 0.0;
}

void Profile::expand_right(double t, double* h0, double* h1, double* h2) const {
  const int k = locate(t);
  if (k < 0 || k >= num_pieces()) {
    *h0 = (k < 0) ? std::numeric_limits<double>::infinity() : 0.0;
    *h1 = 0.0;
    *h2 = 0.0;
    return;
  }
  const double d = t - lo[k];
  *h0 = c0[k] + d * (c1[k] + d * c2[k]);
  *h1 = c1[k] + 2.0 * c2[k] * d;
  *h2 = c2[k];
}

}  // namespace fast_profile
