/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.CachedDeterminantCoefficients

/-!
# Chebyshev coefficient checks for the lower determinant

Exact blockwise computation compares the power coefficients of the weighted
first-kind Chebyshev expansion with the stored lower determinant numerators.
Correctness of the two-level cache transfers the computed equalities to the
direct expansion, and the block results give agreement through degree 512.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 0 through 7. -/
theorem lowerCachedPowerCoefficients0To7 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 0) =
      lowerRightCoefficient (i.val + 0) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 0
through 7. -/
theorem lowerPowerCoefficients0To7 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 0) = lowerRightCoefficient (i.val + 0) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients0To7 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer computation through the certified two-level Chebyshev cache agrees with
the lower determinant's scaled stored power numerators at degrees 8 through 15. -/
theorem lowerCachedPowerCoefficients8To15 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 8) =
      lowerRightCoefficient (i.val + 8) := by
  decide +kernel

/-- By transport from the certified cache, the direct lower determinant power coefficients
agree with the scaled stored power numerators at degrees 8 through 15. -/
theorem lowerPowerCoefficients8To15 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 8) = lowerRightCoefficient (i.val + 8) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients8To15 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 16 through 23. -/
theorem lowerCachedPowerCoefficients16To23 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 16) =
      lowerRightCoefficient (i.val + 16) := by
  decide +kernel

/-- The integer power coefficients of the lower determinant's weighted first-kind Chebyshev
expansion equal the scaled stored power numerators at degrees 16 through 23, by cache
correctness. -/
theorem lowerPowerCoefficients16To23 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 16) = lowerRightCoefficient (i.val + 16) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients16To23 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 24 through 31. -/
theorem lowerCachedPowerCoefficients24To31 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 24) =
      lowerRightCoefficient (i.val + 24) := by
  decide +kernel

/-- The integer power coefficients of the lower determinant's weighted first-kind Chebyshev
expansion equal the scaled stored power numerators at degrees 24 through 31 by cache
correctness. -/
theorem lowerPowerCoefficients24To31 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 24) = lowerRightCoefficient (i.val + 24) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients24To31 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 32 through 39. -/
theorem lowerCachedPowerCoefficients32To39 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 32) =
      lowerRightCoefficient (i.val + 32) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 32
through 39. -/
theorem lowerPowerCoefficients32To39 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 32) = lowerRightCoefficient (i.val + 32) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients32To39 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 40 through 47. -/
theorem lowerCachedPowerCoefficients40To47 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 40) =
      lowerRightCoefficient (i.val + 40) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 40
through 47. -/
theorem lowerPowerCoefficients40To47 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 40) = lowerRightCoefficient (i.val + 40) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients40To47 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 48 through 55. -/
theorem lowerCachedPowerCoefficients48To55 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 48) =
      lowerRightCoefficient (i.val + 48) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 48
through 55. -/
theorem lowerPowerCoefficients48To55 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 48) = lowerRightCoefficient (i.val + 48) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients48To55 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev
cache equal the lower determinant's scaled stored power numerators at degrees 56 through 63. -/
theorem lowerCachedPowerCoefficients56To63 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 56) =
      lowerRightCoefficient (i.val + 56) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 56 through 63. -/
theorem lowerPowerCoefficients56To63 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 56) = lowerRightCoefficient (i.val + 56) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients56To63 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev
cache equal the lower determinant's scaled stored power numerators at degrees 64 through 71. -/
theorem lowerCachedPowerCoefficients64To71 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 64) =
      lowerRightCoefficient (i.val + 64) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 64 through 71. -/
theorem lowerPowerCoefficients64To71 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 64) = lowerRightCoefficient (i.val + 64) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients64To71 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev
cache equal the lower determinant's scaled stored power numerators at degrees 72 through 79. -/
theorem lowerCachedPowerCoefficients72To79 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 72) =
      lowerRightCoefficient (i.val + 72) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 72 through 79. -/
theorem lowerPowerCoefficients72To79 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 72) = lowerRightCoefficient (i.val + 72) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients72To79 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev
cache equal the lower determinant's scaled stored power numerators at degrees 80 through 87. -/
theorem lowerCachedPowerCoefficients80To87 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 80) =
      lowerRightCoefficient (i.val + 80) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 80 through 87. -/
theorem lowerPowerCoefficients80To87 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 80) = lowerRightCoefficient (i.val + 80) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 80)).symm.trans
    (lowerCachedPowerCoefficients80To87 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 88 through 95. -/
theorem lowerCachedPowerCoefficients88To95 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 88) =
      lowerRightCoefficient (i.val + 88) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 88 through 95. -/
theorem lowerPowerCoefficients88To95 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 88) = lowerRightCoefficient (i.val + 88) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 88)).symm.trans
    (lowerCachedPowerCoefficients88To95 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 96 through 103. -/
theorem lowerCachedPowerCoefficients96To103 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 96) =
      lowerRightCoefficient (i.val + 96) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 96 through 103. -/
theorem lowerPowerCoefficients96To103 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 96) = lowerRightCoefficient (i.val + 96) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 96)).symm.trans
    (lowerCachedPowerCoefficients96To103 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 104 through 111. -/
theorem lowerCachedPowerCoefficients104To111 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 104) =
      lowerRightCoefficient (i.val + 104) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 104 through 111. -/
theorem lowerPowerCoefficients104To111 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 104) = lowerRightCoefficient (i.val + 104) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 104)).symm.trans
    (lowerCachedPowerCoefficients104To111 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 112 through 119. -/
theorem lowerCachedPowerCoefficients112To119 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 112) =
      lowerRightCoefficient (i.val + 112) := by
  decide +kernel

/-- By cache correctness, the direct integer power coefficients of the weighted first-kind
Chebyshev expansion equal the lower determinant's scaled stored power numerators at degrees
112 through 119. -/
theorem lowerPowerCoefficients112To119 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 112) = lowerRightCoefficient (i.val + 112) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 112)).symm.trans
    (lowerCachedPowerCoefficients112To119 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 128 through 135. -/
theorem lowerCachedPowerCoefficients128To135 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 128) =
      lowerRightCoefficient (i.val + 128) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 128 through 135. -/
theorem lowerPowerCoefficients128To135 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 128) = lowerRightCoefficient (i.val + 128) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 128)).symm.trans
    (lowerCachedPowerCoefficients128To135 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache shows that the
weighted first-kind Chebyshev expansion's power coefficients equal the lower determinant's
scaled stored power numerators at degrees 136 through 143. -/
theorem lowerCachedPowerCoefficients136To143 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 136) =
      lowerRightCoefficient (i.val + 136) := by
  decide +kernel

/-- The integer power coefficients of the direct weighted first-kind Chebyshev expansion
equal the lower determinant's scaled stored power numerators at degrees 136 through 143
by transport through cache correctness. -/
theorem lowerPowerCoefficients136To143 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 136) = lowerRightCoefficient (i.val + 136) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 136)).symm.trans
    (lowerCachedPowerCoefficients136To143 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 144 through 151, exact integer computation through the certified two-level
first-kind Chebyshev cache gives the lower determinant's scaled stored power numerators. -/
theorem lowerCachedPowerCoefficients144To151 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 144) =
      lowerRightCoefficient (i.val + 144) := by
  decide +kernel

/-- By cache correctness, the direct integer power coefficients of the lower determinant's
weighted first-kind Chebyshev expansion equal the scaled stored power numerators at degrees
144 through 151. -/
theorem lowerPowerCoefficients144To151 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 144) = lowerRightCoefficient (i.val + 144) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 144)).symm.trans
    (lowerCachedPowerCoefficients144To151 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 152 through 159, exact integer computation through the certified two-level
first-kind Chebyshev cache gives the scaled stored power numerators of the lower determinant. -/
theorem lowerCachedPowerCoefficients152To159 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 152) =
      lowerRightCoefficient (i.val + 152) := by
  decide +kernel

/-- At degrees 152 through 159, the direct integer power coefficients of the lower
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem lowerPowerCoefficients152To159 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 152) = lowerRightCoefficient (i.val + 152) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 152)).symm.trans
    (lowerCachedPowerCoefficients152To159 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 160 through 167, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the lower determinant. -/
theorem lowerCachedPowerCoefficients160To167 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 160) = lowerRightCoefficient (i.val + 160) := by
  decide +kernel

/-- At degrees 160 through 167, the direct integer power coefficients of the lower
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem lowerPowerCoefficients160To167 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 160) = lowerRightCoefficient (i.val + 160) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 160)).symm.trans
    (lowerCachedPowerCoefficients160To167 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 168 through 175, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the lower determinant. -/
theorem lowerCachedPowerCoefficients168To175 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 168) = lowerRightCoefficient (i.val + 168) := by
  decide +kernel

/-- At degrees 168 through 175, the direct integer power coefficients of the lower
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem lowerPowerCoefficients168To175 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 168) = lowerRightCoefficient (i.val + 168) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 168)).symm.trans
    (lowerCachedPowerCoefficients168To175 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 176 through 183, the integer power coefficients of the lower determinant
computed using the certified two-level Chebyshev cache equal the scaled stored power
numerators. -/
theorem lowerCachedPowerCoefficients176To183 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 176) =
      lowerRightCoefficient (i.val + 176) := by
  decide +kernel

/-- At degrees 176 through 183, the integer power coefficients of the lower determinant
from its weighted first-kind Chebyshev expansion equal the scaled stored power numerators. -/
theorem lowerPowerCoefficients176To183 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 176) = lowerRightCoefficient (i.val + 176) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients176To183 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 184 through 191, the integer power coefficients of the lower-endpoint
determinant computed through the certified two-level Chebyshev cache agree with the scaled
stored power numerators. -/
theorem lowerCachedPowerCoefficients184To191 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 184) =
      lowerRightCoefficient (i.val + 184) := by
  decide +kernel

/-- At degrees 184 through 191, the integer power coefficients of the lower-endpoint
determinant computed directly from its weighted first-kind Chebyshev expansion agree with
the scaled stored power numerators by transport from the cached computation. -/
theorem lowerPowerCoefficients184To191 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 184) = lowerRightCoefficient (i.val + 184) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients184To191 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 192 through 199, exact integer computation with the certified two-level
Chebyshev cache gives the scaled stored lower determinant power numerators. -/
theorem lowerCachedPowerCoefficients192To199 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 192) =
      lowerRightCoefficient (i.val + 192) := by
  decide +kernel

/-- At degrees 192 through 199, the direct weighted Chebyshev expansion of the lower
determinant gives the scaled stored power numerators by agreement with the two-level
cache. -/
theorem lowerPowerCoefficients192To199 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 192) = lowerRightCoefficient (i.val + 192) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients192To199 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 200 through 207, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the lower determinant. -/
theorem lowerCachedPowerCoefficients200To207 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 200) =
      lowerRightCoefficient (i.val + 200) := by
  decide +kernel

/-- At degrees 200 through 207, the direct integer power coefficients of the lower
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem lowerPowerCoefficients200To207 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 200) = lowerRightCoefficient (i.val + 200) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients200To207 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 208 through 215, the certified two-level Chebyshev cache computes
the integer power coefficients of the lower determinant as the scaled stored power
numerators. -/
theorem lowerCachedPowerCoefficients208To215 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 208) =
      lowerRightCoefficient (i.val + 208) := by
  decide +kernel

/-- At degrees 208 through 215, the integer power coefficients of the lower determinant
from its weighted first-kind Chebyshev expansion agree with the scaled stored power
numerators. -/
theorem lowerPowerCoefficients208To215 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 208) = lowerRightCoefficient (i.val + 208) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 208)).symm.trans
    (lowerCachedPowerCoefficients208To215 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 216 through 223, exact integer computation of the lower endpoint
determinant's weighted first-kind Chebyshev expansion through the certified two-level
cache gives the scaled stored power numerators. -/
theorem lowerCachedPowerCoefficients216To223 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 216) =
      lowerRightCoefficient (i.val + 216) := by
  decide +kernel

/-- At degrees 216 through 223, the direct integer power coefficients of the lower
endpoint determinant's weighted first-kind Chebyshev expansion agree with the scaled
stored power numerators by correctness of the two-level cache. -/
theorem lowerPowerCoefficients216To223 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 216) = lowerRightCoefficient (i.val + 216) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients216To223 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 224 through 231, exact integer computation with the certified two-level
Chebyshev cache gives the scaled stored power numerators of the lower determinant. -/
theorem lowerCachedPowerCoefficients224To231 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 224) =
      lowerRightCoefficient (i.val + 224) := by
  decide +kernel

/-- At degrees 224 through 231, the direct power coefficients of the lower determinant's
weighted Chebyshev expansion equal the scaled stored power numerators, by correctness
of the two-level Chebyshev cache. -/
theorem lowerPowerCoefficients224To231 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 224) = lowerRightCoefficient (i.val + 224) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients224To231 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 232 through 239, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the lower determinant. -/
theorem lowerCachedPowerCoefficients232To239 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 232) =
      lowerRightCoefficient (i.val + 232) := by
  decide +kernel

/-- At degrees 232 through 239, the integer power coefficients of the lower determinant's
weighted first-kind Chebyshev expansion agree with the scaled stored power numerators,
by transport along the cache correctness equality. -/
theorem lowerPowerCoefficients232To239 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 232) = lowerRightCoefficient (i.val + 232) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients232To239 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 240 through 247, the exact integer power coefficients of the lower
determinant computed through the certified two-level Chebyshev cache agree with
the scaled stored power numerators. -/
theorem lowerCachedPowerCoefficients240To247 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 240) =
      lowerRightCoefficient (i.val + 240) := by
  decide +kernel

/-- At degrees 240 through 247, the integer power coefficients of the lower
determinant's weighted first-kind Chebyshev expansion agree with the scaled
stored power numerators, by correctness of the cached computation. -/
theorem lowerPowerCoefficients240To247 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 240) = lowerRightCoefficient (i.val + 240) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients240To247 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 248 through 255, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the lower determinant. -/
theorem lowerCachedPowerCoefficients248To255 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 248) = lowerRightCoefficient (i.val + 248) := by
  decide +kernel

/-- At degrees 248 through 255, the direct integer power coefficients of the lower
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem lowerPowerCoefficients248To255 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 248) = lowerRightCoefficient (i.val + 248) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 248)).symm.trans
    (lowerCachedPowerCoefficients248To255 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 272 through 279, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the lower determinant. -/
theorem lowerCachedPowerCoefficients272To279 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 272) = lowerRightCoefficient (i.val + 272) := by
  decide +kernel

/-- At degrees 272 through 279, the integer power coefficients of the lower determinant's
weighted first-kind Chebyshev expansion agree with the scaled stored power numerators
by correctness of the two-level cache. -/
theorem lowerPowerCoefficients272To279 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 272) = lowerRightCoefficient (i.val + 272) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 272)).symm.trans
    (lowerCachedPowerCoefficients272To279 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 264 through 271, exact integer computation through the certified
two-level Chebyshev cache gives the scaled stored lower determinant power numerators. -/
theorem lowerCachedPowerCoefficients264To271 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 264) =
      lowerRightCoefficient (i.val + 264) := by
  decide +kernel

/-- At degrees 264 through 271, the lower determinant power coefficients from the
weighted Chebyshev expansion agree with the scaled stored power numerators, by
transporting the exact computation through the Chebyshev cache. -/
theorem lowerPowerCoefficients264To271 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 264) = lowerRightCoefficient (i.val + 264) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients264To271 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 280 through 287, the exact integer power coefficients of the lower
determinant computed through the certified two-level Chebyshev cache agree with the
scaled stored power numerators. -/
theorem lowerCachedPowerCoefficients280To287 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 280) =
      lowerRightCoefficient (i.val + 280) := by
  decide +kernel

/-- At degrees 280 through 287, the integer power coefficients of the lower determinant
computed from its weighted Chebyshev expansion agree with the scaled stored power
numerators by correctness of the cache. -/
theorem lowerPowerCoefficients280To287 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 280) = lowerRightCoefficient (i.val + 280) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients280To287 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients of the weighted first-kind Chebyshev expansion,
computed through the certified two-level cache, equal the scaled stored lower determinant
numerators at degrees 288 through 295. -/
theorem lowerCachedPowerCoefficients288To295 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 288) =
      lowerRightCoefficient (i.val + 288) := by
  decide +kernel

/-- By cache correctness, the direct integer power coefficients of the weighted first-kind
Chebyshev expansion equal the scaled stored lower determinant numerators at degrees 288
through 295. -/
theorem lowerPowerCoefficients288To295 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 288) = lowerRightCoefficient (i.val + 288) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients288To295 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 296 through 303. -/
theorem lowerCachedPowerCoefficients296To303 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 296) =
      lowerRightCoefficient (i.val + 296) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 296 through 303. -/
theorem lowerPowerCoefficients296To303 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 296) = lowerRightCoefficient (i.val + 296) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients296To303 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients of the weighted first-kind Chebyshev expansion computed
through the certified two-level cache equal the lower determinant's scaled stored power
numerators at degrees 304 through 311. -/
theorem lowerCachedPowerCoefficients304To311 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 304) =
      lowerRightCoefficient (i.val + 304) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 304
through 311. -/
theorem lowerPowerCoefficients304To311 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 304) = lowerRightCoefficient (i.val + 304) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients304To311 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev
cache equal the lower determinant's scaled stored power numerators at degrees 312 through 319. -/
theorem lowerCachedPowerCoefficients312To319 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 312) =
      lowerRightCoefficient (i.val + 312) := by
  decide +kernel

/-- By transport through cache correctness, the integer power coefficients of the lower
determinant's weighted first-kind Chebyshev expansion equal the scaled stored power
numerators at degrees 312 through 319. -/
theorem lowerPowerCoefficients312To319 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 312) = lowerRightCoefficient (i.val + 312) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients312To319 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 320 through 327. -/
theorem lowerCachedPowerCoefficients320To327 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 320) =
      lowerRightCoefficient (i.val + 320) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 320 through
327. -/
theorem lowerPowerCoefficients320To327 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 320) = lowerRightCoefficient (i.val + 320) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients320To327 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 328 through 335. -/
theorem lowerCachedPowerCoefficients328To335 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 328) =
      lowerRightCoefficient (i.val + 328) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the direct weighted first-kind
Chebyshev expansion equal the lower determinant's scaled stored power numerators at degrees
328 through 335. -/
theorem lowerPowerCoefficients328To335 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 328) = lowerRightCoefficient (i.val + 328) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients328To335 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
power coefficients of the weighted first-kind Chebyshev expansion, which equal the lower
determinant's scaled stored power numerators at degrees 336 through 343. -/
theorem lowerCachedPowerCoefficients336To343 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 336) =
      lowerRightCoefficient (i.val + 336) := by
  decide +kernel

/-- The power coefficients of the direct weighted first-kind Chebyshev expansion equal the
lower determinant's scaled stored power numerators at degrees 336 through 343 by transport
through cache correctness. -/
theorem lowerPowerCoefficients336To343 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 336) = lowerRightCoefficient (i.val + 336) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 336)).symm.trans
    (lowerCachedPowerCoefficients336To343 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 344 through 351. -/
theorem lowerCachedPowerCoefficients344To351 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 344) =
      lowerRightCoefficient (i.val + 344) := by
  decide +kernel

/-- By cache correctness, the direct integer power coefficients of the lower determinant's
weighted first-kind Chebyshev expansion equal the scaled stored power numerators at degrees
344 through 351. -/
theorem lowerPowerCoefficients344To351 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 344) = lowerRightCoefficient (i.val + 344) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 344)).symm.trans
    (lowerCachedPowerCoefficients344To351 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients computed through the certified two-level Chebyshev
cache equal the lower determinant's scaled stored power numerators at degrees 352 through 359. -/
theorem lowerCachedPowerCoefficients352To359 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 352) =
      lowerRightCoefficient (i.val + 352) := by
  decide +kernel

/-- The direct power coefficients of the lower determinant's weighted first-kind Chebyshev
expansion equal the scaled stored power numerators at degrees 352 through 359 by cache correctness. -/
theorem lowerPowerCoefficients352To359 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 352) = lowerRightCoefficient (i.val + 352) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 352)).symm.trans
    (lowerCachedPowerCoefficients352To359 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 360 through 367. -/
theorem lowerCachedPowerCoefficients360To367 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 360) =
      lowerRightCoefficient (i.val + 360) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 360 through 367. -/
theorem lowerPowerCoefficients360To367 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 360) = lowerRightCoefficient (i.val + 360) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients360To367 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 368 through 375. -/
theorem lowerCachedPowerCoefficients368To375 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 368) =
      lowerRightCoefficient (i.val + 368) := by
  decide +kernel

/-- By transport through cache correctness, the integer power coefficients of the lower
determinant's direct weighted first-kind Chebyshev expansion equal the scaled stored power
numerators at degrees 368 through 375. -/
theorem lowerPowerCoefficients368To375 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 368) = lowerRightCoefficient (i.val + 368) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 368)).symm.trans
    (lowerCachedPowerCoefficients368To375 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 376 through 383. -/
theorem lowerCachedPowerCoefficients376To383 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 376) =
      lowerRightCoefficient (i.val + 376) := by
  decide +kernel

/-- By transport through cache correctness, the integer power coefficients of the lower
determinant's weighted first-kind Chebyshev expansion equal the scaled stored power
numerators at degrees 376 through 383. -/
theorem lowerPowerCoefficients376To383 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 376) = lowerRightCoefficient (i.val + 376) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients376To383 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 384 through 391. -/
theorem lowerCachedPowerCoefficients384To391 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 384) =
      lowerRightCoefficient (i.val + 384) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 384 through 391. -/
theorem lowerPowerCoefficients384To391 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 384) = lowerRightCoefficient (i.val + 384) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 384)).symm.trans
    (lowerCachedPowerCoefficients384To391 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 392 through 399. -/
theorem lowerCachedPowerCoefficients392To399 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 392) =
      lowerRightCoefficient (i.val + 392) := by
  decide +kernel

/-- The integer power coefficients of the direct weighted first-kind Chebyshev expansion
equal the lower determinant's scaled stored power numerators at degrees 392 through 399
by transport through cache correctness. -/
theorem lowerPowerCoefficients392To399 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 392) = lowerRightCoefficient (i.val + 392) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 392)).symm.trans
    (lowerCachedPowerCoefficients392To399 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 400 through 407. -/
theorem lowerCachedPowerCoefficients400To407 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 400) =
      lowerRightCoefficient (i.val + 400) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the weighted first-kind Chebyshev
expansion equal the lower determinant's scaled stored power numerators at degrees 400 through 407. -/
theorem lowerPowerCoefficients400To407 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 400) = lowerRightCoefficient (i.val + 400) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 400)).symm.trans
    (lowerCachedPowerCoefficients400To407 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 408 through 415. -/
theorem lowerCachedPowerCoefficients408To415 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 408) =
      lowerRightCoefficient (i.val + 408) := by
  decide +kernel

/-- The integer power coefficients of the lower determinant's direct weighted first-kind
Chebyshev expansion equal the scaled stored power numerators at degrees 408 through 415
by transport through cache correctness. -/
theorem lowerPowerCoefficients408To415 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 408) = lowerRightCoefficient (i.val + 408) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients408To415 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 416 through 423. -/
theorem lowerCachedPowerCoefficients416To423 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 416) =
      lowerRightCoefficient (i.val + 416) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the direct weighted first-kind
Chebyshev expansion equal the lower determinant's scaled stored power numerators at degrees
416 through 423. -/
theorem lowerPowerCoefficients416To423 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 416) = lowerRightCoefficient (i.val + 416) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients416To423 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 424 through 431. -/
theorem lowerCachedPowerCoefficients424To431 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 424) =
      lowerRightCoefficient (i.val + 424) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 424 through 431. -/
theorem lowerPowerCoefficients424To431 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 424) = lowerRightCoefficient (i.val + 424) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 424)).symm.trans
    (lowerCachedPowerCoefficients424To431 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 432 through 439. -/
theorem lowerCachedPowerCoefficients432To439 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 432) =
      lowerRightCoefficient (i.val + 432) := by
  decide +kernel

/-- By transport through cache correctness, the integer power coefficients of the direct weighted
first-kind Chebyshev expansion equal the lower determinant's scaled stored power numerators at
degrees 432 through 439. -/
theorem lowerPowerCoefficients432To439 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 432) = lowerRightCoefficient (i.val + 432) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 432)).symm.trans
    (lowerCachedPowerCoefficients432To439 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 440 through 447. -/
theorem lowerCachedPowerCoefficients440To447 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 440) =
      lowerRightCoefficient (i.val + 440) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 440
through 447. -/
theorem lowerPowerCoefficients440To447 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 440) = lowerRightCoefficient (i.val + 440) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 440)).symm.trans
    (lowerCachedPowerCoefficients440To447 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 448 through 455. -/
theorem lowerCachedPowerCoefficients448To455 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 448) =
      lowerRightCoefficient (i.val + 448) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the direct weighted first-kind
Chebyshev expansion equal the lower determinant's scaled stored power numerators at degrees
448 through 455. -/
theorem lowerPowerCoefficients448To455 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 448) = lowerRightCoefficient (i.val + 448) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 448)).symm.trans
    (lowerCachedPowerCoefficients448To455 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 456 through 463. -/
theorem lowerCachedPowerCoefficients456To463 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 456) =
      lowerRightCoefficient (i.val + 456) := by
  decide +kernel

/-- By cache correctness, the direct power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 456 through 463. -/
theorem lowerPowerCoefficients456To463 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 456) = lowerRightCoefficient (i.val + 456) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 456)).symm.trans
    (lowerCachedPowerCoefficients456To463 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer computation through the certified two-level Chebyshev cache gives the
lower determinant's scaled stored power numerators at degrees 472 through 479. -/
theorem lowerCachedPowerCoefficients472To479 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 472) =
      lowerRightCoefficient (i.val + 472) := by
  decide +kernel

/-- By transport through cache correctness, the integer power coefficients of the lower
determinant's weighted first-kind Chebyshev expansion equal the scaled stored power
numerators at degrees 472 through 479. -/
theorem lowerPowerCoefficients472To479 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 472) = lowerRightCoefficient (i.val + 472) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients472To479 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients computed through the certified two-level Chebyshev
cache equal the lower determinant's scaled stored power numerators at degrees 480 through 487. -/
theorem lowerCachedPowerCoefficients480To487 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 480) =
      lowerRightCoefficient (i.val + 480) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's weighted
first-kind Chebyshev expansion equal the scaled stored power numerators at degrees 480 through 487. -/
theorem lowerPowerCoefficients480To487 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 480) = lowerRightCoefficient (i.val + 480) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients480To487 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 488 through 495. -/
theorem lowerCachedPowerCoefficients488To495 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 488) =
      lowerRightCoefficient (i.val + 488) := by
  decide +kernel

/-- By transport through cache correctness, the direct integer power coefficients of the weighted
Chebyshev expansion equal the lower determinant's scaled stored power numerators at degrees
488 through 495. -/
theorem lowerPowerCoefficients488To495 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 488) = lowerRightCoefficient (i.val + 488) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients488To495 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 496 through 503. -/
theorem lowerCachedPowerCoefficients496To503 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 496) =
      lowerRightCoefficient (i.val + 496) := by
  decide +kernel

/-- By cache correctness, the integer power coefficients of the lower determinant's direct
weighted first-kind Chebyshev expansion equal the scaled stored power numerators at degrees
496 through 503. -/
theorem lowerPowerCoefficients496To503 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 496) = lowerRightCoefficient (i.val + 496) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients496To503 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 504 through 511. -/
theorem lowerCachedPowerCoefficients504To511 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 504) =
      lowerRightCoefficient (i.val + 504) := by
  decide +kernel

/-- The integer power coefficients of the lower determinant's weighted first-kind Chebyshev
expansion equal the scaled stored power numerators at degrees 504 through 511 by transport
through cache correctness. -/
theorem lowerPowerCoefficients504To511 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 504) = lowerRightCoefficient (i.val + 504) := by
  intro i
  rw [← lowerCachedLeftCoefficient_eq]
  exact lowerCachedPowerCoefficients504To511 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- Exact integer power coefficients computed through the certified two-level Chebyshev cache
equal the lower determinant's scaled stored power numerators at degrees 256 through 263. -/
theorem lowerCachedPowerCoefficients256To263 : ∀ i : Fin 8,
    lowerCachedLeftCoefficient (i.val + 256) =
      lowerRightCoefficient (i.val + 256) := by
  decide +kernel

/-- By transport through cache correctness, the integer power coefficients of the lower
determinant's direct weighted first-kind Chebyshev expansion equal the scaled stored power
numerators at degrees 256 through 263. -/
theorem lowerPowerCoefficients256To263 : ∀ i : Fin 8,
    lowerLeftCoefficient (i.val + 256) = lowerRightCoefficient (i.val + 256) := by
  intro i
  exact (lowerCachedLeftCoefficient_eq (i.val + 256)).symm.trans
    (lowerCachedPowerCoefficients256To263 i)

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial
