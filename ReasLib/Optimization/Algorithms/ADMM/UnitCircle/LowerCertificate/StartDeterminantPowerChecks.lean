/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/glowinski_admm_counterexample/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.CachedDeterminantCoefficients

/-!
# Chebyshev coefficient checks for the start determinant

The power coefficients of the start endpoint's weighted first-kind Chebyshev
expansion are checked against stored integer numerators. Exact cache
computations and the separate constant-coefficient check supply the
equalities, which are assembled for all degrees from zero through 512.
-/

public section

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 1 through 7, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients1To7 : ∀ i : Fin 7,
    startLeftCoefficient (i.val + 1) = startRightCoefficient (i.val + 1) := by
  decide +kernel

/-- At degrees 0 through 7, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients0To7 : ∀ i : Fin 8,
    startLeftCoefficient i = startRightCoefficient i := by
  intro i
  by_cases hz : i.val = 0
  · simpa only [hz] using startConstantCoefficient_eq
  · have h := startPowerCoefficients1To7 ⟨i.val - 1, by omega⟩
    simpa only [Nat.sub_add_cancel (show 1 ≤ i.val by omega)] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 8 through 15, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients8To15 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 8) = startRightCoefficient (i.val + 8) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 16 through 23, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients16To23 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 16) = startRightCoefficient (i.val + 16) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 24 through 31, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients24To31 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 24) = startRightCoefficient (i.val + 24) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem startSparsePowerCoefficients56To63 : ∀ i : Fin 8,
    startSparseLeftCoefficient (i.val + 56) = startRightCoefficient (i.val + 56) := by
  decide +kernel

/-- At degrees 56 through 63, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients56To63 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 56) = startRightCoefficient (i.val + 56) := by
  intro i
  exact (startSparseLeftCoefficient_eq (i.val + 56)).symm.trans (startSparsePowerCoefficients56To63 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem startSparsePowerCoefficients64To71 : ∀ i : Fin 8,
    startSparseLeftCoefficient (i.val + 64) = startRightCoefficient (i.val + 64) := by
  decide +kernel

/-- At degrees 64 through 71, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients64To71 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 64) = startRightCoefficient (i.val + 64) := by
  intro i
  exact (startSparseLeftCoefficient_eq (i.val + 64)).symm.trans (startSparsePowerCoefficients64To71 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem startSparsePowerCoefficients72To79 : ∀ i : Fin 8,
    startSparseLeftCoefficient (i.val + 72) = startRightCoefficient (i.val + 72) := by
  decide +kernel

/-- At degrees 72 through 79, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients72To79 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 72) = startRightCoefficient (i.val + 72) := by
  intro i
  exact (startSparseLeftCoefficient_eq (i.val + 72)).symm.trans (startSparsePowerCoefficients72To79 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem startSparsePowerCoefficients80To87 : ∀ i : Fin 8,
    startSparseLeftCoefficient (i.val + 80) = startRightCoefficient (i.val + 80) := by
  decide +kernel

/-- At degrees 80 through 87, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients80To87 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 80) = startRightCoefficient (i.val + 80) := by
  intro i
  exact (startSparseLeftCoefficient_eq (i.val + 80)).symm.trans (startSparsePowerCoefficients80To87 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 88 through 95, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients88To95 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 88) = startRightCoefficient (i.val + 88) := by
  decide +kernel

/-- At degrees 88 through 95, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients88To95 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 88) = startRightCoefficient (i.val + 88) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 88)).symm.trans
    (startCachedPowerCoefficients88To95 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 96 through 103, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients96To103 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 96) = startRightCoefficient (i.val + 96) := by
  decide +kernel

/-- At degrees 96 through 103, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients96To103 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 96) = startRightCoefficient (i.val + 96) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 96)).symm.trans
    (startCachedPowerCoefficients96To103 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 104 through 111, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients104To111 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 104) = startRightCoefficient (i.val + 104) := by
  decide +kernel

/-- At degrees 104 through 111, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients104To111 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 104) = startRightCoefficient (i.val + 104) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 104)).symm.trans
    (startCachedPowerCoefficients104To111 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 112 through 119, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients112To119 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 112) = startRightCoefficient (i.val + 112) := by
  decide +kernel

/-- At degrees 112 through 119, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients112To119 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 112) = startRightCoefficient (i.val + 112) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 112)).symm.trans
    (startCachedPowerCoefficients112To119 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 120 through 127, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients120To127 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 120) = startRightCoefficient (i.val + 120) := by
  decide +kernel

/-- At degrees 120 through 127, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients120To127 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 120) = startRightCoefficient (i.val + 120) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 120)).symm.trans
    (startCachedPowerCoefficients120To127 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 128 through 135, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients128To135 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 128) = startRightCoefficient (i.val + 128) := by
  decide +kernel

/-- At degrees 128 through 135, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients128To135 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 128) = startRightCoefficient (i.val + 128) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 128)).symm.trans
    (startCachedPowerCoefficients128To135 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 136 through 143, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients136To143 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 136) = startRightCoefficient (i.val + 136) := by
  decide +kernel

/-- At degrees 136 through 143, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients136To143 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 136) = startRightCoefficient (i.val + 136) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 136)).symm.trans
    (startCachedPowerCoefficients136To143 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 144 through 151, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients144To151 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 144) = startRightCoefficient (i.val + 144) := by
  decide +kernel

/-- At degrees 144 through 151, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients144To151 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 144) = startRightCoefficient (i.val + 144) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 144)).symm.trans
    (startCachedPowerCoefficients144To151 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 152 through 159, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients152To159 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 152) = startRightCoefficient (i.val + 152) := by
  decide +kernel

/-- At degrees 152 through 159, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients152To159 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 152) = startRightCoefficient (i.val + 152) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 152)).symm.trans
    (startCachedPowerCoefficients152To159 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 160 through 167, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients160To167 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 160) = startRightCoefficient (i.val + 160) := by
  decide +kernel

/-- At degrees 160 through 167, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients160To167 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 160) = startRightCoefficient (i.val + 160) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 160)).symm.trans
    (startCachedPowerCoefficients160To167 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 168 through 175, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients168To175 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 168) = startRightCoefficient (i.val + 168) := by
  decide +kernel

/-- At degrees 168 through 175, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients168To175 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 168) = startRightCoefficient (i.val + 168) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 168)).symm.trans
    (startCachedPowerCoefficients168To175 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 176 through 183, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients176To183 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 176) = startRightCoefficient (i.val + 176) := by
  decide +kernel

/-- At degrees 176 through 183, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients176To183 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 176) = startRightCoefficient (i.val + 176) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 176)).symm.trans
    (startCachedPowerCoefficients176To183 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 184 through 191, exact integer computation of the start determinant's
weighted Chebyshev power coefficients through the certified two-level cache gives
the scaled stored power numerators. -/
theorem startCachedPowerCoefficients184To191 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 184) = startRightCoefficient (i.val + 184) := by
  decide +kernel

/-- At degrees 184 through 191, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients184To191 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 184) = startRightCoefficient (i.val + 184) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 184)).symm.trans
    (startCachedPowerCoefficients184To191 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 192 through 199, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients192To199 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 192) = startRightCoefficient (i.val + 192) := by
  decide +kernel

/-- At degrees 192 through 199, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients192To199 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 192) = startRightCoefficient (i.val + 192) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 192)).symm.trans
    (startCachedPowerCoefficients192To199 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 200 through 207, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients200To207 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 200) = startRightCoefficient (i.val + 200) := by
  decide +kernel

/-- At degrees 200 through 207, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients200To207 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 200) = startRightCoefficient (i.val + 200) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 200)).symm.trans
    (startCachedPowerCoefficients200To207 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 208 through 215, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients208To215 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 208) = startRightCoefficient (i.val + 208) := by
  decide +kernel

/-- At degrees 208 through 215, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients208To215 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 208) = startRightCoefficient (i.val + 208) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 208)).symm.trans
    (startCachedPowerCoefficients208To215 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 216 through 223, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients216To223 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 216) =
      startRightCoefficient (i.val + 216) := by
  decide +kernel

/-- At degrees 216 through 223, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients216To223 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 216) = startRightCoefficient (i.val + 216) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 216)).symm.trans
    (startCachedPowerCoefficients216To223 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 224 through 231, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients224To231 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 224) =
      startRightCoefficient (i.val + 224) := by
  decide +kernel

/-- At degrees 224 through 231, correctness of the two-level cache identifies the direct
integer power coefficients of the start determinant's weighted first-kind Chebyshev
expansion with the scaled stored power numerators. -/
theorem startPowerCoefficients224To231 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 224) = startRightCoefficient (i.val + 224) := by
  intro i
  rw [← startCachedLeftCoefficient_eq]
  exact startCachedPowerCoefficients224To231 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 336 through 343, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients336To343 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 336) = startRightCoefficient (i.val + 336) := by
  decide +kernel

/-- At degrees 336 through 343, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients336To343 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 336) = startRightCoefficient (i.val + 336) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 336)).symm.trans
    (startCachedPowerCoefficients336To343 i)

/-- At degrees 416 through 423, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients416To423 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 416) =
      startRightCoefficient (i.val + 416) := by
  decide +kernel

/-- At degrees 416 through 423, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients416To423 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 416) = startRightCoefficient (i.val + 416) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 416)).symm.trans
    (startCachedPowerCoefficients416To423 i)

/-- At degrees 448 through 455, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients448To455 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 448) = startRightCoefficient (i.val + 448) := by
  decide +kernel

/-- At degrees 448 through 455, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients448To455 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 448) = startRightCoefficient (i.val + 448) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 448)).symm.trans
    (startCachedPowerCoefficients448To455 i)

/-- At degrees 464 through 471, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients464To471 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 464) =
      startRightCoefficient (i.val + 464) := by
  decide +kernel

/-- At degrees 464 through 471, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients464To471 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 464) = startRightCoefficient (i.val + 464) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 464)).symm.trans
    (startCachedPowerCoefficients464To471 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 32 through 39, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients32To39 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 32) = startRightCoefficient (i.val + 32) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 40 through 47, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients40To47 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 40) = startRightCoefficient (i.val + 40) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 48 through 55, the integer power coefficients of the start determinant
computed from its weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators. -/
theorem startPowerCoefficients48To55 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 48) = startRightCoefficient (i.val + 48) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 232 through 239, exact integer computation of the start determinant's
weighted first-kind Chebyshev expansion through the certified two-level cache gives
the scaled stored power numerators. -/
theorem startCachedPowerCoefficients232To239 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 232) = startRightCoefficient (i.val + 232) := by
  decide +kernel

/-- At degrees 232 through 239, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients232To239 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 232) = startRightCoefficient (i.val + 232) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 232)).symm.trans
    (startCachedPowerCoefficients232To239 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 240 through 247, exact integer computation of the start determinant's
weighted first-kind Chebyshev expansion through the certified two-level cache gives
the scaled stored power numerators. -/
theorem startCachedPowerCoefficients240To247 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 240) = startRightCoefficient (i.val + 240) := by
  decide +kernel

/-- At degrees 240 through 247, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients240To247 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 240) = startRightCoefficient (i.val + 240) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 240)).symm.trans
    (startCachedPowerCoefficients240To247 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 248 through 255, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients248To255 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 248) = startRightCoefficient (i.val + 248) := by
  decide +kernel

/-- At degrees 248 through 255, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients248To255 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 248) = startRightCoefficient (i.val + 248) := by
  intro i
  rw [← startCachedLeftCoefficient_eq]
  exact startCachedPowerCoefficients248To255 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 256 through 263, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients256To263 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 256) = startRightCoefficient (i.val + 256) := by
  decide +kernel

/-- At degrees 256 through 263, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients256To263 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 256) = startRightCoefficient (i.val + 256) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 256)).symm.trans
    (startCachedPowerCoefficients256To263 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 264 through 271, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients264To271 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 264) = startRightCoefficient (i.val + 264) := by
  decide +kernel

/-- At degrees 264 through 271, correctness of the two-level Chebyshev cache gives
equality of the direct integer power coefficients of the start determinant's weighted
first-kind Chebyshev expansion with the scaled stored power numerators. -/
theorem startPowerCoefficients264To271 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 264) = startRightCoefficient (i.val + 264) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 264)).symm.trans
    (startCachedPowerCoefficients264To271 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 272 through 279, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients272To279 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 272) = startRightCoefficient (i.val + 272) := by
  decide +kernel

/-- At degrees 272 through 279, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients272To279 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 272) = startRightCoefficient (i.val + 272) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 272)).symm.trans
    (startCachedPowerCoefficients272To279 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 280 through 287, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients280To287 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 280) = startRightCoefficient (i.val + 280) := by
  decide +kernel

/-- At degrees 280 through 287, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients280To287 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 280) = startRightCoefficient (i.val + 280) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 280)).symm.trans
    (startCachedPowerCoefficients280To287 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 288 through 295, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients288To295 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 288) = startRightCoefficient (i.val + 288) := by
  decide +kernel

/-- At degrees 288 through 295, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients288To295 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 288) = startRightCoefficient (i.val + 288) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 288)).symm.trans
    (startCachedPowerCoefficients288To295 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 296 through 303, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients296To303 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 296) = startRightCoefficient (i.val + 296) := by
  decide +kernel

/-- At degrees 296 through 303, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients296To303 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 296) = startRightCoefficient (i.val + 296) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 296)).symm.trans
    (startCachedPowerCoefficients296To303 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 304 through 311, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients304To311 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 304) = startRightCoefficient (i.val + 304) := by
  decide +kernel

/-- At degrees 304 through 311, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients304To311 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 304) = startRightCoefficient (i.val + 304) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 304)).symm.trans
    (startCachedPowerCoefficients304To311 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 312 through 319, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients312To319 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 312) = startRightCoefficient (i.val + 312) := by
  decide +kernel

/-- At degrees 312 through 319, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients312To319 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 312) = startRightCoefficient (i.val + 312) := by
  intro i
  rw [← startCachedLeftCoefficient_eq]
  exact startCachedPowerCoefficients312To319 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 320 through 327, exact integer computation through the certified two-level
Chebyshev cache gives the scaled stored power numerators of the start determinant. -/
theorem startCachedPowerCoefficients320To327 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 320) = startRightCoefficient (i.val + 320) := by
  decide +kernel

/-- At degrees 320 through 327, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients320To327 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 320) = startRightCoefficient (i.val + 320) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 320)).symm.trans
    (startCachedPowerCoefficients320To327 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 328 through 335, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients328To335 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 328) =
      startRightCoefficient (i.val + 328) := by
  decide +kernel

/-- At degrees 328 through 335, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients328To335 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 328) = startRightCoefficient (i.val + 328) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 328)).symm.trans
    (startCachedPowerCoefficients328To335 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 344 through 351, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients344To351 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 344) =
      startRightCoefficient (i.val + 344) := by
  decide +kernel

/-- At degrees 344 through 351, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients344To351 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 344) = startRightCoefficient (i.val + 344) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 344)).symm.trans
    (startCachedPowerCoefficients344To351 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 352 through 359, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients352To359 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 352) =
      startRightCoefficient (i.val + 352) := by
  decide +kernel

/-- At degrees 352 through 359, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients352To359 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 352) = startRightCoefficient (i.val + 352) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 352)).symm.trans
    (startCachedPowerCoefficients352To359 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 360 through 367, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients360To367 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 360) =
      startRightCoefficient (i.val + 360) := by
  decide +kernel

/-- At degrees 360 through 367, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients360To367 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 360) = startRightCoefficient (i.val + 360) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 360)).symm.trans
    (startCachedPowerCoefficients360To367 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 368 through 375, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients368To375 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 368) = startRightCoefficient (i.val + 368) := by
  decide +kernel

/-- At degrees 368 through 375, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients368To375 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 368) = startRightCoefficient (i.val + 368) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 368)).symm.trans
    (startCachedPowerCoefficients368To375 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 376 through 383, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients376To383 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 376) =
      startRightCoefficient (i.val + 376) := by
  decide +kernel

/-- At degrees 376 through 383, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients376To383 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 376) = startRightCoefficient (i.val + 376) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 376)).symm.trans
    (startCachedPowerCoefficients376To383 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 384 through 391, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients384To391 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 384) =
      startRightCoefficient (i.val + 384) := by
  decide +kernel

/-- At degrees 384 through 391, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients384To391 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 384) = startRightCoefficient (i.val + 384) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 384)).symm.trans
    (startCachedPowerCoefficients384To391 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 392 through 399, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients392To399 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 392) =
      startRightCoefficient (i.val + 392) := by
  decide +kernel

/-- At degrees 392 through 399, correctness of the certified two-level Chebyshev cache
identifies the direct integer power coefficients of the start determinant with the
scaled stored power numerators. -/
theorem startPowerCoefficients392To399 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 392) = startRightCoefficient (i.val + 392) := by
  intro i
  rw [← startCachedLeftCoefficient_eq]
  exact startCachedPowerCoefficients392To399 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 400 through 407, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients400To407 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 400) = startRightCoefficient (i.val + 400) := by
  decide +kernel

/-- At degrees 400 through 407, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients400To407 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 400) = startRightCoefficient (i.val + 400) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 400)).symm.trans
    (startCachedPowerCoefficients400To407 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 408 through 415, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients408To415 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 408) =
      startRightCoefficient (i.val + 408) := by
  decide +kernel

/-- At degrees 408 through 415, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients408To415 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 408) = startRightCoefficient (i.val + 408) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 408)).symm.trans
    (startCachedPowerCoefficients408To415 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 424 through 431, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients424To431 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 424) = startRightCoefficient (i.val + 424) := by
  decide +kernel

/-- At degrees 424 through 431, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients424To431 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 424) = startRightCoefficient (i.val + 424) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 424)).symm.trans
    (startCachedPowerCoefficients424To431 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 432 through 439, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients432To439 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 432) = startRightCoefficient (i.val + 432) := by
  decide +kernel

/-- At degrees 432 through 439, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients432To439 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 432) = startRightCoefficient (i.val + 432) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 432)).symm.trans
    (startCachedPowerCoefficients432To439 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 440 through 447, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients440To447 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 440) = startRightCoefficient (i.val + 440) := by
  decide +kernel

/-- At degrees 440 through 447, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients440To447 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 440) = startRightCoefficient (i.val + 440) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 440)).symm.trans
    (startCachedPowerCoefficients440To447 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 456 through 463, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients456To463 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 456) =
      startRightCoefficient (i.val + 456) := by
  decide +kernel

/-- At degrees 456 through 463, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients456To463 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 456) = startRightCoefficient (i.val + 456) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 456)).symm.trans
    (startCachedPowerCoefficients456To463 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 472 through 479, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients472To479 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 472) =
      startRightCoefficient (i.val + 472) := by
  decide +kernel

/-- At degrees 472 through 479, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients472To479 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 472) = startRightCoefficient (i.val + 472) := by
  intro i
  rw [← startCachedLeftCoefficient_eq]
  exact startCachedPowerCoefficients472To479 i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 480 through 487, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients480To487 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 480) = startRightCoefficient (i.val + 480) := by
  decide +kernel

/-- At degrees 480 through 487, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients480To487 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 480) = startRightCoefficient (i.val + 480) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 480)).symm.trans
    (startCachedPowerCoefficients480To487 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 488 through 495, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients488To495 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 488) = startRightCoefficient (i.val + 488) := by
  decide +kernel

/-- At degrees 488 through 495, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients488To495 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 488) = startRightCoefficient (i.val + 488) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 488)).symm.trans
    (startCachedPowerCoefficients488To495 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 496 through 503, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients496To503 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 496) = startRightCoefficient (i.val + 496) := by
  decide +kernel

/-- At degrees 496 through 503, correctness of the two-level cache gives equality
between the direct integer power coefficients of the start determinant's weighted first-kind
Chebyshev expansion and the scaled stored power numerators. -/
theorem startPowerCoefficients496To503 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 496) = startRightCoefficient (i.val + 496) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 496)).symm.trans
    (startCachedPowerCoefficients496To503 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degrees 504 through 511, exact integer computation of the start determinant's
weighted first-kind Chebyshev power coefficients through the certified two-level cache
gives the scaled stored power numerators. -/
theorem startCachedPowerCoefficients504To511 : ∀ i : Fin 8,
    startCachedLeftCoefficient (i.val + 504) =
      startRightCoefficient (i.val + 504) := by
  decide +kernel

/-- At degrees 504 through 511, the direct integer power coefficients of the start
determinant's weighted first-kind Chebyshev expansion agree with the scaled stored
power numerators by correctness of the two-level cache. -/
theorem startPowerCoefficients504To511 : ∀ i : Fin 8,
    startLeftCoefficient (i.val + 504) = startRightCoefficient (i.val + 504) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 504)).symm.trans
    (startCachedPowerCoefficients504To511 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- At degree 512, exact integer computation through the certified two-level cache
gives the scaled stored power numerator for the start determinant's weighted
first-kind Chebyshev expansion. -/
theorem startCachedPowerCoefficient512 : ∀ i : Fin 1,
    startCachedLeftCoefficient (i.val + 512) =
      startRightCoefficient (i.val + 512) := by
  decide +kernel

/-- At degree 512, correctness of the two-level cache identifies the direct integer
power coefficient of the start determinant's weighted first-kind Chebyshev expansion
with the scaled stored power numerator. -/
theorem startPowerCoefficient512 : ∀ i : Fin 1,
    startLeftCoefficient (i.val + 512) = startRightCoefficient (i.val + 512) := by
  intro i
  exact (startCachedLeftCoefficient_eq (i.val + 512)).symm.trans
    (startCachedPowerCoefficient512 i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
/-- The integer power coefficients of the start determinant's weighted first-kind
Chebyshev expansion equal the scaled stored power numerators at degrees 0 through 512. -/
theorem startPowerCoefficients_eq : ∀ i : Fin 513,
    startLeftCoefficient i = startRightCoefficient i := by
  intro i
  by_cases h0 : i.val < 8
  · simpa only [Nat.add_zero] using startPowerCoefficients0To7 ⟨i.val, h0⟩
  by_cases h1 : i.val < 16
  · have he := startPowerCoefficients8To15 ⟨i.val - 8, by omega⟩
    simpa only [Nat.sub_add_cancel (show 8 ≤ i.val by omega)] using he
  by_cases h2 : i.val < 24
  · have he := startPowerCoefficients16To23 ⟨i.val - 16, by omega⟩
    simpa only [Nat.sub_add_cancel (show 16 ≤ i.val by omega)] using he
  by_cases h3 : i.val < 32
  · have he := startPowerCoefficients24To31 ⟨i.val - 24, by omega⟩
    simpa only [Nat.sub_add_cancel (show 24 ≤ i.val by omega)] using he
  by_cases h4 : i.val < 40
  · have he := startPowerCoefficients32To39 ⟨i.val - 32, by omega⟩
    simpa only [Nat.sub_add_cancel (show 32 ≤ i.val by omega)] using he
  by_cases h5 : i.val < 48
  · have he := startPowerCoefficients40To47 ⟨i.val - 40, by omega⟩
    simpa only [Nat.sub_add_cancel (show 40 ≤ i.val by omega)] using he
  by_cases h6 : i.val < 56
  · have he := startPowerCoefficients48To55 ⟨i.val - 48, by omega⟩
    simpa only [Nat.sub_add_cancel (show 48 ≤ i.val by omega)] using he
  by_cases h7 : i.val < 64
  · have he := startPowerCoefficients56To63 ⟨i.val - 56, by omega⟩
    simpa only [Nat.sub_add_cancel (show 56 ≤ i.val by omega)] using he
  by_cases h8 : i.val < 72
  · have he := startPowerCoefficients64To71 ⟨i.val - 64, by omega⟩
    simpa only [Nat.sub_add_cancel (show 64 ≤ i.val by omega)] using he
  by_cases h9 : i.val < 80
  · have he := startPowerCoefficients72To79 ⟨i.val - 72, by omega⟩
    simpa only [Nat.sub_add_cancel (show 72 ≤ i.val by omega)] using he
  by_cases h10 : i.val < 88
  · have he := startPowerCoefficients80To87 ⟨i.val - 80, by omega⟩
    simpa only [Nat.sub_add_cancel (show 80 ≤ i.val by omega)] using he
  by_cases h11 : i.val < 96
  · have he := startPowerCoefficients88To95 ⟨i.val - 88, by omega⟩
    simpa only [Nat.sub_add_cancel (show 88 ≤ i.val by omega)] using he
  by_cases h12 : i.val < 104
  · have he := startPowerCoefficients96To103 ⟨i.val - 96, by omega⟩
    simpa only [Nat.sub_add_cancel (show 96 ≤ i.val by omega)] using he
  by_cases h13 : i.val < 112
  · have he := startPowerCoefficients104To111 ⟨i.val - 104, by omega⟩
    simpa only [Nat.sub_add_cancel (show 104 ≤ i.val by omega)] using he
  by_cases h14 : i.val < 120
  · have he := startPowerCoefficients112To119 ⟨i.val - 112, by omega⟩
    simpa only [Nat.sub_add_cancel (show 112 ≤ i.val by omega)] using he
  by_cases h15 : i.val < 128
  · have he := startPowerCoefficients120To127 ⟨i.val - 120, by omega⟩
    simpa only [Nat.sub_add_cancel (show 120 ≤ i.val by omega)] using he
  by_cases h16 : i.val < 136
  · have he := startPowerCoefficients128To135 ⟨i.val - 128, by omega⟩
    simpa only [Nat.sub_add_cancel (show 128 ≤ i.val by omega)] using he
  by_cases h17 : i.val < 144
  · have he := startPowerCoefficients136To143 ⟨i.val - 136, by omega⟩
    simpa only [Nat.sub_add_cancel (show 136 ≤ i.val by omega)] using he
  by_cases h18 : i.val < 152
  · have he := startPowerCoefficients144To151 ⟨i.val - 144, by omega⟩
    simpa only [Nat.sub_add_cancel (show 144 ≤ i.val by omega)] using he
  by_cases h19 : i.val < 160
  · have he := startPowerCoefficients152To159 ⟨i.val - 152, by omega⟩
    simpa only [Nat.sub_add_cancel (show 152 ≤ i.val by omega)] using he
  by_cases h20 : i.val < 168
  · have he := startPowerCoefficients160To167 ⟨i.val - 160, by omega⟩
    simpa only [Nat.sub_add_cancel (show 160 ≤ i.val by omega)] using he
  by_cases h21 : i.val < 176
  · have he := startPowerCoefficients168To175 ⟨i.val - 168, by omega⟩
    simpa only [Nat.sub_add_cancel (show 168 ≤ i.val by omega)] using he
  by_cases h22 : i.val < 184
  · have he := startPowerCoefficients176To183 ⟨i.val - 176, by omega⟩
    simpa only [Nat.sub_add_cancel (show 176 ≤ i.val by omega)] using he
  by_cases h23 : i.val < 192
  · have he := startPowerCoefficients184To191 ⟨i.val - 184, by omega⟩
    simpa only [Nat.sub_add_cancel (show 184 ≤ i.val by omega)] using he
  by_cases h24 : i.val < 200
  · have he := startPowerCoefficients192To199 ⟨i.val - 192, by omega⟩
    simpa only [Nat.sub_add_cancel (show 192 ≤ i.val by omega)] using he
  by_cases h25 : i.val < 208
  · have he := startPowerCoefficients200To207 ⟨i.val - 200, by omega⟩
    simpa only [Nat.sub_add_cancel (show 200 ≤ i.val by omega)] using he
  by_cases h26 : i.val < 216
  · have he := startPowerCoefficients208To215 ⟨i.val - 208, by omega⟩
    simpa only [Nat.sub_add_cancel (show 208 ≤ i.val by omega)] using he
  by_cases h27 : i.val < 224
  · have he := startPowerCoefficients216To223 ⟨i.val - 216, by omega⟩
    simpa only [Nat.sub_add_cancel (show 216 ≤ i.val by omega)] using he
  by_cases h28 : i.val < 232
  · have he := startPowerCoefficients224To231 ⟨i.val - 224, by omega⟩
    simpa only [Nat.sub_add_cancel (show 224 ≤ i.val by omega)] using he
  by_cases h29 : i.val < 240
  · have he := startPowerCoefficients232To239 ⟨i.val - 232, by omega⟩
    simpa only [Nat.sub_add_cancel (show 232 ≤ i.val by omega)] using he
  by_cases h30 : i.val < 248
  · have he := startPowerCoefficients240To247 ⟨i.val - 240, by omega⟩
    simpa only [Nat.sub_add_cancel (show 240 ≤ i.val by omega)] using he
  by_cases h31 : i.val < 256
  · have he := startPowerCoefficients248To255 ⟨i.val - 248, by omega⟩
    simpa only [Nat.sub_add_cancel (show 248 ≤ i.val by omega)] using he
  by_cases h32 : i.val < 264
  · have he := startPowerCoefficients256To263 ⟨i.val - 256, by omega⟩
    simpa only [Nat.sub_add_cancel (show 256 ≤ i.val by omega)] using he
  by_cases h33 : i.val < 272
  · have he := startPowerCoefficients264To271 ⟨i.val - 264, by omega⟩
    simpa only [Nat.sub_add_cancel (show 264 ≤ i.val by omega)] using he
  by_cases h34 : i.val < 280
  · have he := startPowerCoefficients272To279 ⟨i.val - 272, by omega⟩
    simpa only [Nat.sub_add_cancel (show 272 ≤ i.val by omega)] using he
  by_cases h35 : i.val < 288
  · have he := startPowerCoefficients280To287 ⟨i.val - 280, by omega⟩
    simpa only [Nat.sub_add_cancel (show 280 ≤ i.val by omega)] using he
  by_cases h36 : i.val < 296
  · have he := startPowerCoefficients288To295 ⟨i.val - 288, by omega⟩
    simpa only [Nat.sub_add_cancel (show 288 ≤ i.val by omega)] using he
  by_cases h37 : i.val < 304
  · have he := startPowerCoefficients296To303 ⟨i.val - 296, by omega⟩
    simpa only [Nat.sub_add_cancel (show 296 ≤ i.val by omega)] using he
  by_cases h38 : i.val < 312
  · have he := startPowerCoefficients304To311 ⟨i.val - 304, by omega⟩
    simpa only [Nat.sub_add_cancel (show 304 ≤ i.val by omega)] using he
  by_cases h39 : i.val < 320
  · have he := startPowerCoefficients312To319 ⟨i.val - 312, by omega⟩
    simpa only [Nat.sub_add_cancel (show 312 ≤ i.val by omega)] using he
  by_cases h40 : i.val < 328
  · have he := startPowerCoefficients320To327 ⟨i.val - 320, by omega⟩
    simpa only [Nat.sub_add_cancel (show 320 ≤ i.val by omega)] using he
  by_cases h41 : i.val < 336
  · have he := startPowerCoefficients328To335 ⟨i.val - 328, by omega⟩
    simpa only [Nat.sub_add_cancel (show 328 ≤ i.val by omega)] using he
  by_cases h42 : i.val < 344
  · have he := startPowerCoefficients336To343 ⟨i.val - 336, by omega⟩
    simpa only [Nat.sub_add_cancel (show 336 ≤ i.val by omega)] using he
  by_cases h43 : i.val < 352
  · have he := startPowerCoefficients344To351 ⟨i.val - 344, by omega⟩
    simpa only [Nat.sub_add_cancel (show 344 ≤ i.val by omega)] using he
  by_cases h44 : i.val < 360
  · have he := startPowerCoefficients352To359 ⟨i.val - 352, by omega⟩
    simpa only [Nat.sub_add_cancel (show 352 ≤ i.val by omega)] using he
  by_cases h45 : i.val < 368
  · have he := startPowerCoefficients360To367 ⟨i.val - 360, by omega⟩
    simpa only [Nat.sub_add_cancel (show 360 ≤ i.val by omega)] using he
  by_cases h46 : i.val < 376
  · have he := startPowerCoefficients368To375 ⟨i.val - 368, by omega⟩
    simpa only [Nat.sub_add_cancel (show 368 ≤ i.val by omega)] using he
  by_cases h47 : i.val < 384
  · have he := startPowerCoefficients376To383 ⟨i.val - 376, by omega⟩
    simpa only [Nat.sub_add_cancel (show 376 ≤ i.val by omega)] using he
  by_cases h48 : i.val < 392
  · have he := startPowerCoefficients384To391 ⟨i.val - 384, by omega⟩
    simpa only [Nat.sub_add_cancel (show 384 ≤ i.val by omega)] using he
  by_cases h49 : i.val < 400
  · have he := startPowerCoefficients392To399 ⟨i.val - 392, by omega⟩
    simpa only [Nat.sub_add_cancel (show 392 ≤ i.val by omega)] using he
  by_cases h50 : i.val < 408
  · have he := startPowerCoefficients400To407 ⟨i.val - 400, by omega⟩
    simpa only [Nat.sub_add_cancel (show 400 ≤ i.val by omega)] using he
  by_cases h51 : i.val < 416
  · have he := startPowerCoefficients408To415 ⟨i.val - 408, by omega⟩
    simpa only [Nat.sub_add_cancel (show 408 ≤ i.val by omega)] using he
  by_cases h52 : i.val < 424
  · have he := startPowerCoefficients416To423 ⟨i.val - 416, by omega⟩
    simpa only [Nat.sub_add_cancel (show 416 ≤ i.val by omega)] using he
  by_cases h53 : i.val < 432
  · have he := startPowerCoefficients424To431 ⟨i.val - 424, by omega⟩
    simpa only [Nat.sub_add_cancel (show 424 ≤ i.val by omega)] using he
  by_cases h54 : i.val < 440
  · have he := startPowerCoefficients432To439 ⟨i.val - 432, by omega⟩
    simpa only [Nat.sub_add_cancel (show 432 ≤ i.val by omega)] using he
  by_cases h55 : i.val < 448
  · have he := startPowerCoefficients440To447 ⟨i.val - 440, by omega⟩
    simpa only [Nat.sub_add_cancel (show 440 ≤ i.val by omega)] using he
  by_cases h56 : i.val < 456
  · have he := startPowerCoefficients448To455 ⟨i.val - 448, by omega⟩
    simpa only [Nat.sub_add_cancel (show 448 ≤ i.val by omega)] using he
  by_cases h57 : i.val < 464
  · have he := startPowerCoefficients456To463 ⟨i.val - 456, by omega⟩
    simpa only [Nat.sub_add_cancel (show 456 ≤ i.val by omega)] using he
  by_cases h58 : i.val < 472
  · have he := startPowerCoefficients464To471 ⟨i.val - 464, by omega⟩
    simpa only [Nat.sub_add_cancel (show 464 ≤ i.val by omega)] using he
  by_cases h59 : i.val < 480
  · have he := startPowerCoefficients472To479 ⟨i.val - 472, by omega⟩
    simpa only [Nat.sub_add_cancel (show 472 ≤ i.val by omega)] using he
  by_cases h60 : i.val < 488
  · have he := startPowerCoefficients480To487 ⟨i.val - 480, by omega⟩
    simpa only [Nat.sub_add_cancel (show 480 ≤ i.val by omega)] using he
  by_cases h61 : i.val < 496
  · have he := startPowerCoefficients488To495 ⟨i.val - 488, by omega⟩
    simpa only [Nat.sub_add_cancel (show 488 ≤ i.val by omega)] using he
  by_cases h62 : i.val < 504
  · have he := startPowerCoefficients496To503 ⟨i.val - 496, by omega⟩
    simpa only [Nat.sub_add_cancel (show 496 ≤ i.val by omega)] using he
  by_cases h63 : i.val < 512
  · have he := startPowerCoefficients504To511 ⟨i.val - 504, by omega⟩
    simpa only [Nat.sub_add_cancel (show 504 ≤ i.val by omega)] using he
  have he := startPowerCoefficient512 ⟨i.val - 512, by omega⟩
  simpa only [Nat.sub_add_cancel (show 512 ≤ i.val by omega)] using he

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial
