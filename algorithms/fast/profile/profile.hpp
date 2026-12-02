#pragma once

#include <limits>
#include <vector>

// Projection profile of one action (Section 2 of the revised paper):
//   P(theta) = min { d(p, pbar) : b^T p <= theta, p in the simplex }.
// P is +inf for theta < theta_min, convex and non-increasing on [theta_min, inf),
// and zero on [theta_zero, inf), where theta_zero = b^T pbar.
// On [theta_min, theta_zero] it consists of pieces k = 0, ..., K-1 with
//   P(theta) = c0[k] + c1[k] * x + c2[k] * x^2,   x = theta - lo[k],
// for theta in [lo[k], lo[k+1]], where lo[K] = theta_zero.
// The derivative of P on piece k is c1[k] + 2 c2[k] x = -(optimal multiplier).
namespace fast_profile {

struct Profile {
  double theta_min = 0.0;
  double theta_zero = 0.0;
  std::vector<double> lo;
  std::vector<double> c0;
  std::vector<double> c1;
  std::vector<double> c2;

  int num_pieces() const { return static_cast<int>(lo.size()); }
  double piece_hi(int k) const {
    return (k + 1 < num_pieces()) ? lo[k + 1] : theta_zero;
  }
  // Index k of the piece with lo[k] <= theta < hi(k); num_pieces() if theta >= theta_zero
  // (or if there are no pieces); -1 if theta < theta_min.
  int locate(double theta) const;
  // P(theta); +inf below theta_min.
  double eval(double theta) const;
  // Coefficients (h0, h1, h2) of P(t + x) = h0 + h1 x + h2 x^2 for the piece that contains
  // the right neighbourhood of t (zero polynomial at or beyond theta_zero).
  void expand_right(double t, double* h0, double* h1, double* h2) const;
};

}  // namespace fast_profile
