/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionThree.HamiltonIvey.Dual
import ReasLib.Geometry.DifferentialGeometry.Analysis.Convex.SupportFunction

/-! # Support directions of the Hamilton–Ivey region -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Set DifferentialGeometry.Analysis.Convex
open scoped Matrix.Norms.Frobenius

variable {K t : ℝ}

lemma zero_mem_hamiltonIveyConvexMatrixRegion (hK : 0 < K) (ht : 0 ≤ t) :
    (0 : Matrix (Fin 3) (Fin 3) ℝ) ∈ hamiltonIveyConvexMatrixRegion K t := by
  have hs : scalarSectionalLowerBarrier3 K t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hK.le)
      (by positivity)
  exact ⟨Matrix.isHermitian_zero, by
    simp [hamiltonIveyConvexBarrier, hamiltonIveyBarrier, hs]⟩

lemma zero_mem_hamiltonIveyConvexMatrixRegionEuclidean (hK : 0 < K) (ht : 0 ≤ t) :
    (0 : EuclideanSpace ℝ (Fin 3 × Fin 3)) ∈ hamiltonIveyConvexMatrixRegionEuclidean K t := by
  rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff, map_zero]
  exact zero_mem_hamiltonIveyConvexMatrixRegion hK ht

namespace HamiltonIvey

/-- Excess of the largest eigenvalue over each of the other two, summed. -/
def spread (ν : Fin 3 → ℝ) : ℝ := 2 * ν 0 - ν 1 - ν 2

lemma spread_nonneg {ν : Fin 3 → ℝ} (hν : Antitone ν) : 0 ≤ spread ν := by
  unfold spread
  linarith [hν (by decide : (0 : Fin 3) ≤ 1), hν (by decide : (0 : Fin 3) ≤ 2)]

/-- Pairings with all matrices in the region, in the eigenbasis of the normal. -/
def values (K t : ℝ) (ν : Fin 3 → ℝ) : Set ℝ :=
  {x | ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A ∈ hamiltonIveyConvexMatrixRegion K t ∧
    x = ∑ i, ν i * A i i}

lemma inner_values (K t : ℝ) (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    {x | ∃ A ∈ hamiltonIveyConvexMatrixRegionEuclidean K t, x = inner ℝ v A} =
      values K t (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀ :=
  Matrix.inner_values_traceRegion (fun x => hamiltonIveyConvexBarrier K t (max (-x) 0)) v (finCongr (Fintype.card_fin 3).symm)

/-- A diagonal matrix with two equal least eigenvalues realizes the barrier. -/
lemma diagonal_value_mem (hK : 0 < K) (ht : 0 ≤ t) (ν : Fin 3 → ℝ) {X : ℝ}
    (hX : K / (1 + 4 * K * t) ≤ X) :
    hamiltonIveyConvexBarrier K t X * ν 0 + X * spread ν ∈ values K t ν := by
  let d : Fin 3 → ℝ := ![hamiltonIveyConvexBarrier K t X + 2 * X, -X, -X]
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have hB : -3 * X ≤ hamiltonIveyConvexBarrier K t X := by
    refine le_trans ?_ (scalarSectionalLowerBarrier3_le_hamiltonIveyConvexBarrier K t X)
    unfold scalarSectionalLowerBarrier3
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonpos_left hX (by norm_num)
  refine ⟨Matrix.diagonal d, ⟨Matrix.isHermitian_diagonal _, ?_⟩, ?_⟩
  · have hmin : (Matrix.diagonal d).rayleighInf = -X := by
      apply Matrix.rayleighInf_diagonal_eq_of_min d 2
      intro i
      fin_cases i <;> simp [d]
      linarith
    have htr : (Matrix.diagonal d).trace = hamiltonIveyConvexBarrier K t X := by
      simp [Matrix.trace, Matrix.diag, d, Fin.sum_univ_three]
      ring
    rw [hmin, htr]
    simp [hX0]
  · simp [d, spread, Fin.sum_univ_three]
    ring

theorem dual_isGreatest_values (hK : 0 < K) (ht : 0 ≤ t)
    {ν : Fin 3 → ℝ} (hν : Antitone ν) (hneg : ν 0 < 0) :
    IsGreatest (values K t ν) (dual K t (ν 0) (spread ν)) := by
  refine ⟨?_, ?_⟩
  · rw [← dual_attained hK ht]
    exact diagonal_value_mem hK ht ν (maximizer_feasible hK ht _ _)
  rintro _ ⟨A, hA, rfl⟩
  let X := max (-A.rayleighInf) 0
  refine le_trans ?_ (le_dual hK ht hneg (spread_nonneg hν) (X := X) (le_max_right _ _))
  have hdiag := A.sum_mul_diag_le_trace (d := ν) (c := ν 0) (b := -X)
    (fun i => hν (Fin.zero_le i)) (neg_le.mp (le_max_left _ _))
  have hbar : hamiltonIveyConvexBarrier K t X ≤ A.trace := hA.2
  simp only [Fin.sum_univ_three, spread] at hdiag ⊢
  linarith only [hdiag, mul_le_mul_of_nonpos_right hbar hneg.le]

/-- A single positive-slope tangent furnishes a growing lower bound when the
top coefficient is nonnegative and the normal is nonzero. -/
lemma values_unbounded (hK : 0 < K) (ht : 0 ≤ t) {ν : Fin 3 → ℝ}
    (hν : Antitone ν) (hpos : 0 ≤ ν 0) (hne : ν ≠ 0) : ¬ BddAbove (values K t ν) := by
  have hc : 0 < ν 0 + spread ν := by
    by_contra! h
    apply hne
    have h1 := hν (by decide : (0 : Fin 3) ≤ 1)
    have h2 := hν (by decide : (0 : Fin 3) ≤ 2)
    unfold spread at h
    funext i
    fin_cases i <;> simp <;> linarith
  rintro ⟨C, hC⟩
  let B := K * Real.exp (1 + 2) / (1 + 2 * K * t)
  obtain ⟨X, hX⟩ := exists_gt (max (K / (1 + 4 * K * t)) ((C + B * ν 0) / (ν 0 + spread ν)))
  obtain ⟨hfeas, hlt⟩ := max_lt_iff.mp hX
  have hX0 : 0 ≤ X := le_trans (by positivity) hfeas.le
  have htan : 1 * X - B ≤ hamiltonIveyConvexBarrier K t X :=
    hamiltonIveyTangentLine_le_hamiltonIveyConvexBarrier hK ht hX0
  linarith only [hC (diagonal_value_mem hK ht ν hfeas.le),
    (div_lt_iff₀ hc).mp hlt, mul_le_mul_of_nonneg_right htan hpos]

lemma zero_isGreatest_values (hK : 0 < K) (ht : 0 ≤ t) :
    IsGreatest (values K t 0) 0 := by
  refine ⟨⟨_, zero_mem_hamiltonIveyConvexMatrixRegion hK ht, by simp⟩, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  simp

lemma spectrum_eq_zero_iff (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀ = 0 ↔
      EuclideanSpace.symmetricMatrix v = 0 := by
  let hA := EuclideanSpace.symmetricMatrix_isHermitian v
  constructor
  · intro hv
    apply hA.eigenvalues_eq_zero_iff.mp
    funext i
    simp [Matrix.IsHermitian.eigenvalues, hv]
  · intro hv
    exact funext (hA.eigenvalues₀_eq_zero_of_rank_eq_zero (by rw [hv, Matrix.rank_zero]))

end HamiltonIvey

open HamiltonIvey

/-- Closed formula for the support, using the real supremum convention of zero
in unbounded directions. -/
def hamiltonIveyConvexMatrixRegionSupportEuclidean (K t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) : ℝ :=
  let ν := (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀
  if ν 0 < 0 then dual K t (ν 0) (spread ν) else 0

/-- The same spectral coordinates give the time derivative without a branch
test at the moving intersection of the two constraints. -/
def hamiltonIveyConvexMatrixRegionSupportDeriv (K t : ℝ)
    (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) : ℝ :=
  let ν := (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀
  if ν 0 < 0 then dualDeriv K t (ν 0) (spread ν) else 0

lemma mem_finiteSupportDirections_hamiltonIvey_region_iff
    (hK : 0 < K) (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    v ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K t) ↔
      (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀ 0 < 0 ∨
        EuclideanSpace.symmetricMatrix v = 0 := by
  let hν := (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀_antitone
  change BddAbove _ ↔ _
  rw [inner_values, ← spectrum_eq_zero_iff]
  constructor
  · intro hv
    by_cases h : (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀ 0 < 0
    · exact Or.inl h
    · exact Or.inr (by_contra fun hn => values_unbounded hK ht hν (le_of_not_gt h) hn hv)
  · rintro (h | h)
    · exact (dual_isGreatest_values hK ht hν h).bddAbove
    · rw [h]
      exact (zero_isGreatest_values hK ht).bddAbove

theorem hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_supportFunction
    (hK : 0 < K) (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    hamiltonIveyConvexMatrixRegionSupportEuclidean K t v =
      supportFunction (hamiltonIveyConvexMatrixRegionEuclidean K t) v := by
  let hν := (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀_antitone
  unfold supportFunction hamiltonIveyConvexMatrixRegionSupportEuclidean
  rw [inner_values]
  dsimp only
  split
  · next h => exact (dual_isGreatest_values hK ht hν h).csSup_eq.symm
  · next h =>
    by_cases hz : (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀ = 0
    · rw [hz]
      exact (zero_isGreatest_values hK ht).csSup_eq.symm
    · exact (Real.sSup_of_not_bddAbove (values_unbounded hK ht hν (le_of_not_gt h) hz)).symm

lemma hamiltonIveyConvexMatrixRegionSupportEuclidean_hasDerivAt
    (hK : 0 < K) (ht : 0 ≤ t) (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    HasDerivAt (fun τ => hamiltonIveyConvexMatrixRegionSupportEuclidean K τ v)
      (hamiltonIveyConvexMatrixRegionSupportDeriv K t v) t := by
  by_cases h : (EuclideanSpace.symmetricMatrix_isHermitian v).eigenvalues₀ 0 < 0
  · simp only [hamiltonIveyConvexMatrixRegionSupportEuclidean,
      hamiltonIveyConvexMatrixRegionSupportDeriv, ite_eq_left h]
    exact dual_hasDerivAt hK ht h _
  · simpa only [hamiltonIveyConvexMatrixRegionSupportEuclidean,
      hamiltonIveyConvexMatrixRegionSupportDeriv, ite_eq_right h] using hasDerivAt_const t (0 : ℝ)

theorem hamiltonIveyConvexMatrixRegionSupportEuclidean_continuousOn
    (hK : 0 < K) (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    ContinuousOn (fun τ => hamiltonIveyConvexMatrixRegionSupportEuclidean K τ v) (Ici 0) :=
  fun _ ht => (hamiltonIveyConvexMatrixRegionSupportEuclidean_hasDerivAt hK ht v).continuousAt.continuousWithinAt

lemma hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_zero_of_symm_zero
    (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) (hv : EuclideanSpace.symmetricMatrix v = 0) :
    hamiltonIveyConvexMatrixRegionSupportEuclidean K t v = 0 := by
  simp [hamiltonIveyConvexMatrixRegionSupportEuclidean, (spectrum_eq_zero_iff v).mpr hv]

lemma hamiltonIveyConvexMatrixRegionSupportDeriv_eq_zero_of_symm_zero
    (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) (hv : EuclideanSpace.symmetricMatrix v = 0) :
    hamiltonIveyConvexMatrixRegionSupportDeriv K t v = 0 := by
  simp [hamiltonIveyConvexMatrixRegionSupportDeriv, (spectrum_eq_zero_iff v).mpr hv]

theorem hamiltonIveyConvexMatrixRegionEuclidean_mem_iff_forall_support_le
    (hK : 0 < K) (ht : 0 ≤ t) (p : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    p ∈ hamiltonIveyConvexMatrixRegionEuclidean K t ↔
      ∀ v ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K t),
        inner ℝ v p ≤ hamiltonIveyConvexMatrixRegionSupportEuclidean K t v := by
  simp_rw [hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_supportFunction hK ht]
  exact mem_iff_support_le (isClosed_hamiltonIveyConvexMatrixRegionEuclidean hK)
    nonempty_hamiltonIveyConvexMatrixRegionEuclidean
    (convex_hamiltonIveyConvexMatrixRegionEuclidean hK ht)

end DifferentialGeometry.Geometry.Curvature.DimensionThree
