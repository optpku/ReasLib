/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DiagonalChebyshev

/-!
# Checks for the diagonal Chebyshev transform

These exact integer checks compare monomial coefficients computed by the diagonal
Chebyshev transform with the stored diagonal numerator. The checks group
coefficients into blocks of eight and handle the degree-256 coefficient on its own.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.Data

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 8 through 15, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck8To15 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 8) 0 = Leaves.diagonalTree.get (i.val + 8) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 24 through 31, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck24To31 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 24) 0 = Leaves.diagonalTree.get (i.val + 24) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 32 through 39, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck32To39 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 32) 0 = Leaves.diagonalTree.get (i.val + 32) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 48 through 55, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck48To55 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 48) 0 = Leaves.diagonalTree.get (i.val + 48) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 56 through 63, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck56To63 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 56) 0 = Leaves.diagonalTree.get (i.val + 56) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 88 through 95, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck88To95 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 88) 0 = Leaves.diagonalTree.get (i.val + 88) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 112 through 119, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck112To119 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 112) 0 = Leaves.diagonalTree.get (i.val + 112) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 128 through 135, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck128To135 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 128) 0 = Leaves.diagonalTree.get (i.val + 128) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 152 through 159, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck152To159 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 152) 0 = Leaves.diagonalTree.get (i.val + 152) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 160 through 167, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck160To167 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 160) 0 = Leaves.diagonalTree.get (i.val + 160) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 184 through 191, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck184To191 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 184) 0 = Leaves.diagonalTree.get (i.val + 184) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 200 through 207, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck200To207 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 200) 0 = Leaves.diagonalTree.get (i.val + 200) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 208 through 215, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck208To215 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 208) 0 = Leaves.diagonalTree.get (i.val + 208) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 216 through 223, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck216To223 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 216) 0 = Leaves.diagonalTree.get (i.val + 216) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 224 through 231, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck224To231 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 224) 0 = Leaves.diagonalTree.get (i.val + 224) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 232 through 239, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck232To239 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 232) 0 = Leaves.diagonalTree.get (i.val + 232) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 240 through 247, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebCoefficientCheck240To247 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 240) 0 = Leaves.diagonalTree.get (i.val + 240) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 104 through 111, the integer power coefficients computed by the
diagonal Chebyshev transform agree exactly with the stored diagonal numerators. -/
theorem diagonalChebChunk13 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 104) 0 = Leaves.diagonalTree.get (i.val + 104) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 40 through 47, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck40To47 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 40) 0 = Leaves.diagonalTree.get (i.val + 40) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 80 through 87, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck80To87 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 80) 0 = Leaves.diagonalTree.get (i.val + 80) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 96 through 103, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck96To103 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 96) 0 = Leaves.diagonalTree.get (i.val + 96) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 120 through 127, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck120To127 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 120) 0 = Leaves.diagonalTree.get (i.val + 120) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 136 through 143, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck136To143 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 136) 0 = Leaves.diagonalTree.get (i.val + 136) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 144 through 151, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck144To151 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 144) 0 = Leaves.diagonalTree.get (i.val + 144) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 168 through 175, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck168To175 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 168) 0 = Leaves.diagonalTree.get (i.val + 168) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 176 through 183, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck176To183 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 176) 0 = Leaves.diagonalTree.get (i.val + 176) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 192 through 199, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck192To199 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 192) 0 = Leaves.diagonalTree.get (i.val + 192) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 248 through 255, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck248To255 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 248) 0 = Leaves.diagonalTree.get (i.val + 248) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degree 256, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck256 : ∀ i : Fin 1,
    diagonalChebPolynomial.getD (i.val + 256) 0 = Leaves.diagonalTree.get (i.val + 256) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 64 through 71, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck64To71 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 64) 0 = Leaves.diagonalTree.get (i.val + 64) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 72 through 79, the integer Chebyshev coefficients agree with the stored diagonal coefficient tree. -/
theorem diagonalChebCoefficientCheck72To79 : ∀ i : Fin 8,
    diagonalChebPolynomial.getD (i.val + 72) 0 = Leaves.diagonalTree.get (i.val + 72) := by
  decide +kernel

end ADMM.UnitCircle.LowerCertificate.Data
