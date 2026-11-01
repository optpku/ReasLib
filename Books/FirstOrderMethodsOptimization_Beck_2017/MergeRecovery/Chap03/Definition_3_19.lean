import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_17
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Definition_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_21
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_17
import ReasLib.MergeRecovery.PrivateAccess

open InnerProductSpace (toDual toDualMap)
open WithLp (ofLp toLp)
open scoped Gradient Pointwise

noncomputable section

section

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/- Definition 3.19 is `source-facing`: it defines the stationary-point predicate for the
`ℓ₁`-regularized problem. The owner abstraction in this domain is the chapter composite
stationarity predicate `is_stationary_point`; the `ℓ₁` subdifferential expression only appears in
the source-facing specification theorem below. -/

theorem source0_is_l1_regularized_stationary_point_iff_coordinatewise
    {f : E → EReal} {lam : ℝ} (hlam : 0 ≤ lam) {x : E} :
    is_l1_regularized_stationary_point f lam x ↔
      is_differentiable_at f x ∧
        ∀ i,
          (0 < x i → (∇ (fun y ↦ (f y).toReal) x) i = -lam) ∧
            (x i < 0 → (∇ (fun y ↦ (f y).toReal) x) i = lam) ∧
              (x i = 0 → (∇ (fun y ↦ (f y).toReal) x) i ∈ Set.Icc (-lam) lam) := by
  let gradx : E := ∇ (fun y ↦ (f y).toReal) x
  rw [is_l1_regularized_stationary_point_iff_smul_subdifferentialAt hlam]
  constructor
  · rintro ⟨hdiff, hsub⟩
    refine ⟨hdiff, ?_⟩
    rw [Set.mem_smul_set] at hsub
    rcases hsub with ⟨φ, hφ, hEqφ⟩
    rcases (toDual ℝ E).surjective φ with ⟨w, rfl⟩
    have hw : w ∈ innerProductSubdifferentialAt (fun y : E ↦ ‖y‖₁) x := by
      simpa [mem_innerProductSubdifferentialAt_iff,
        InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hφ
    have hwEq : lam • w = -gradx := by
      apply (toDualMap ℝ E).injective
      simpa [gradx, InnerProductSpace.toDual_apply_eq_toDualMap_apply] using hEqφ
    have hwcoord := mem_euclideanSubdifferentialAt_l1_norm_iff.1 hw
    intro i
    constructor
    · intro hxi
      have hsign : w i = 1 := by
        have hi : x i ≠ 0 := ne_of_gt hxi
        simpa [Real.sign_of_pos hxi] using hwcoord.1 i (by simpa using hi)
      have hi : lam * w i = -(gradx i) := by
        have hEval := congrArg (fun v : E ↦ v i) hwEq
        simpa [Pi.smul_apply] using hEval
      rw [hsign] at hi
      have hgrad_i : gradx i = -lam := by linarith
      simpa [gradx] using hgrad_i
    · constructor
      · intro hxi
        have hsign : w i = -1 := by
          have hi : x i ≠ 0 := ne_of_lt hxi
          simpa [Real.sign_of_neg hxi] using hwcoord.1 i (by simpa using hi)
        have hi : lam * w i = -(gradx i) := by
          have hEval := congrArg (fun v : E ↦ v i) hwEq
          simpa [Pi.smul_apply] using hEval
        rw [hsign] at hi
        have hgrad_i : gradx i = lam := by linarith
        simpa [gradx] using hgrad_i
      · intro hxi
        have hwbound : |w i| ≤ 1 := by
          simpa using hwcoord.2 i (by simpa using hxi)
        have hi : lam * w i = -(gradx i) := by
          have hEval := congrArg (fun v : E ↦ v i) hwEq
          simpa [Pi.smul_apply] using hEval
        have hgrad_abs : |gradx i| ≤ lam := by
          calc
            |gradx i| = |-(gradx i)| := by rw [abs_neg]
            _ = |lam * w i| := by rw [← hi]
            _ = lam * |w i| := by rw [abs_mul, abs_of_nonneg hlam]
            _ ≤ lam * 1 := mul_le_mul_of_nonneg_left hwbound hlam
            _ = lam := by ring
        exact Set.mem_Icc.mpr (abs_le.mp hgrad_abs)
  · rintro ⟨hdiff, hcoord⟩
    refine ⟨hdiff, ?_⟩
    by_cases hlam0 : lam = 0
    · have hgrad_zero : gradx = 0 := by
        ext i
        by_cases hxi_pos : 0 < x i
        · simpa [gradx, hlam0] using (hcoord i).1 hxi_pos
        · by_cases hxi_neg : x i < 0
          · simpa [gradx, hlam0] using (hcoord i).2.1 hxi_neg
          · have hxi_zero : x i = 0 := by linarith
            have hmem : gradx i ∈ Set.Icc (-lam) lam := by
              simpa [gradx] using (hcoord i).2.2 hxi_zero
            have hzero : gradx i = 0 := by
              have hle := (Set.mem_Icc.mp hmem).2
              have hge := (Set.mem_Icc.mp hmem).1
              simpa [hlam0] using le_antisymm hle (by simpa [hlam0] using hge)
            exact hzero
      have hw : toLp 2 (sgn (ofLp x)) ∈ innerProductSubdifferentialAt (fun y : E ↦ ‖y‖₁) x := by
        rw [source0_subdifferentialAt_l1_norm_eq_coordinatewise_sign_constraints]
        exact ⟨sgn (ofLp x), sign_vector_mem_l1CoordinateSubgradientVectors (ofLp x), by simp⟩
      have hw' :
          toDualMap ℝ E (toLp 2 (sgn (ofLp x))) ∈
            subdifferentialAt (fun y : E ↦ ‖y‖₁) x := by
        simpa [mem_innerProductSubdifferentialAt_iff] using hw
      refine Set.mem_smul_set.mpr ?_
      refine ⟨toDualMap ℝ E (toLp 2 (sgn (ofLp x))), hw', ?_⟩
      simp [hlam0, hgrad_zero, gradx, InnerProductSpace.toDual_apply_eq_toDualMap_apply]
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm hlam0)
      let w : E := (-lam⁻¹) • gradx
      have hw : w ∈ innerProductSubdifferentialAt (fun y : E ↦ ‖y‖₁) x := by
        rw [source0_mem_euclideanSubdifferentialAt_l1_norm_iff]
        constructor
        · intro i hxi
          have hxi' : x i ≠ 0 := by simpa using hxi
          rcases lt_or_gt_of_ne hxi' with hxi_neg | hxi_pos
          · have hgrad_i : gradx i = lam := by
              simpa [gradx] using (hcoord i).2.1 hxi_neg
            calc
              w i = (-lam⁻¹) * gradx i := by simp [w]
              _ = -1 := by rw [hgrad_i]; field_simp [hlam0]
              _ = Real.sign (x i) := by simp [Real.sign_of_neg hxi_neg]
          · have hgrad_i : gradx i = -lam := by
              simpa [gradx] using (hcoord i).1 hxi_pos
            calc
              w i = (-lam⁻¹) * gradx i := by simp [w]
              _ = 1 := by rw [hgrad_i]; field_simp [hlam0]
              _ = Real.sign (x i) := by simp [Real.sign_of_pos hxi_pos]
        · intro i hxi
          have hmem : gradx i ∈ Set.Icc (-lam) lam := by
            simpa [gradx] using (hcoord i).2.2 (by simpa using hxi)
          have hgrad_abs : |gradx i| ≤ lam := by
            exact abs_le.mpr (Set.mem_Icc.mp hmem)
          calc
            |w i| = |(-lam⁻¹) * gradx i| := by simp [w]
            _ = lam⁻¹ * |gradx i| := by rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.2 hlam)]
            _ ≤ lam⁻¹ * lam := mul_le_mul_of_nonneg_left hgrad_abs (inv_nonneg.2 hlam)
            _ = 1 := by field_simp [hlam0]
      have hw' :
          toDualMap ℝ E w ∈
            subdifferentialAt (fun y : E ↦ ‖y‖₁) x := by
        simpa [mem_innerProductSubdifferentialAt_iff] using hw
      have hwEq : lam • w = -gradx := by
        ext i
        calc
          (lam • w) i = lam * ((-lam⁻¹) * gradx i) := by simp [w]
          _ = -gradx i := by field_simp [hlam0]
      refine Set.mem_smul_set.mpr ?_
      refine ⟨toDualMap ℝ E w, hw', ?_⟩
      simpa [InnerProductSpace.toDual_apply_eq_toDualMap_apply] using congrArg (toDualMap ℝ E) hwEq

end
