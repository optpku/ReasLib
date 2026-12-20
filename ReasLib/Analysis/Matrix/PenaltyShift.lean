/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive definite penalty shifts

If a real symmetric matrix `H` has a strictly positive quadratic form on the
nonzero vectors in the kernel of `Aᵀ`, there is a nonnegative scalar `σ` for
which `H + σ • (A * Aᵀ)` is positive definite. The added quadratic form
is `σ` times the squared Euclidean norm of the constraint residual `Aᵀ *ᵥ d`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 10.
-/

namespace Matrix

noncomputable section

variable {n m : ℕ}

/-- The quadratic form of `H + σ A Aᵀ` at `d` is the quadratic form of `H` plus
`σ` times the self-dot-product of the constraint residual `Aᵀ d`. -/
private lemma dotProduct_penaltyShift_mulVec
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ) (d : Fin n → ℝ) :
    dotProduct d ((H + σ • (A * Aᵀ)).mulVec d) =
      dotProduct d (H.mulVec d) + σ * dotProduct (Aᵀ.mulVec d) (Aᵀ.mulVec d) := by
  have hPenalty :
      dotProduct d ((A * Aᵀ).mulVec d) = dotProduct (Aᵀ.mulVec d) (Aᵀ.mulVec d) := by
    have htranspose : d ᵥ* A = Aᵀ.mulVec d := by
      simpa only [Matrix.transpose_transpose] using Matrix.vecMul_transpose Aᵀ d
    calc
      dotProduct d ((A * Aᵀ).mulVec d) = dotProduct d (A.mulVec (Aᵀ.mulVec d)) := by
          rw [Matrix.mulVec_mulVec]
      _ = dotProduct (d ᵥ* A) (Aᵀ.mulVec d) := by
          rw [Matrix.dotProduct_mulVec]
      _ = dotProduct (Aᵀ.mulVec d) (Aᵀ.mulVec d) := by
          rw [htranspose]
  -- Expand the penalty shift once and isolate the quadratic contribution of `A Aᵀ`.
  calc
    dotProduct d ((H + σ • (A * Aᵀ)).mulVec d)
      = dotProduct d (H.mulVec d) + σ * dotProduct d ((A * Aᵀ).mulVec d) := by
          rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul]
          simp [smul_eq_mul]
    _ = dotProduct d (H.mulVec d) + σ * dotProduct (Aᵀ.mulVec d) (Aᵀ.mulVec d) := by
          rw [hPenalty]

/-- If the quadratic form of `H` is strictly positive on nonzero vectors in `ker Aᵀ`,
some nonnegative Gram penalty makes the shifted form strictly positive on the unit sphere. -/
private lemma exists_nonneg_penalty_pos_on_unitSphere
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (hpos : ∀ d : Fin n → ℝ, d ≠ 0 → Aᵀ.mulVec d = 0 → 0 < dotProduct d (H.mulVec d))
    [inst : Nontrivial (Fin n → ℝ)] :
    ∃ σ : ℝ, 0 ≤ σ ∧
      ∀ d : Fin n → ℝ, ‖d‖ = 1 → 0 < dotProduct d ((H + σ • (A * Aᵀ)).mulVec d) := by
  classical
  let q : (Fin n → ℝ) → ℝ := fun d ↦ dotProduct d (H.mulVec d)
  let p : (Fin n → ℝ) → ℝ := fun d ↦ dotProduct (Aᵀ.mulVec d) (Aᵀ.mulVec d)
  let K : Set (Fin n → ℝ) := Metric.sphere (0 : Fin n → ℝ) 1 ∩ { d : Fin n → ℝ | q d ≤ 0 }
  have hq_cont : Continuous q := by
    -- The quadratic form is a finite sum of products of coordinate functions.
    apply continuous_finsetSum
    intro i _
    apply (continuous_apply i).mul
    simp only [Matrix.mulVec, dotProduct]
    apply continuous_finsetSum
    intro j _
    exact continuous_const.mul (continuous_apply j)
  have hp_cont : Continuous p := by
    -- The penalty term is continuous because it is a quadratic polynomial in `d`.
    have hresidual (i : Fin m) : Continuous fun d : Fin n → ℝ ↦ (Aᵀ.mulVec d) i := by
      simp only [Matrix.mulVec, dotProduct]
      apply continuous_finsetSum
      intro j _
      exact continuous_const.mul (continuous_apply j)
    apply continuous_finsetSum
    intro i _
    exact (hresidual i).mul (hresidual i)
  have hsphere_compact : IsCompact (Metric.sphere (0 : Fin n → ℝ) 1) := isCompact_sphere _ _
  by_cases hK_empty : K = ∅
  · refine ⟨0, le_rfl, ?_⟩
    intro d hd_norm
    have hd_sphere : d ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hd_norm
    have hq_pos : 0 < q d := by
      by_contra hq_nonpos
      have hk : d ∈ K := ⟨hd_sphere, le_of_not_gt hq_nonpos⟩
      have hK_not_nonempty : ¬ K.Nonempty := by simp [hK_empty]
      exact hK_not_nonempty ⟨d, hk⟩
    -- If the bad set is empty, the unshifted quadratic form is already positive on the sphere.
    simpa [q, dotProduct_penaltyShift_mulVec] using hq_pos
  · have hK_compact : IsCompact K := by
      -- The bad set is the compact sphere intersected with a closed sublevel set of `q`.
      dsimp [K]
      exact hsphere_compact.inter_right (isClosed_le hq_cont continuous_const)
    have hK_nonempty : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
    obtain ⟨d0, hd0K, hd0min⟩ := hK_compact.exists_isMinOn hK_nonempty hp_cont.continuousOn
    have hd0_norm : ‖d0‖ = 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hd0K.1
    have hd0_ne : d0 ≠ 0 := by
      intro hd0_zero
      have : ‖d0‖ = 0 := by simp [hd0_zero]
      linarith
    have hp_d0_ne : p d0 ≠ 0 := by
      intro hp_zero
      have hd0_ker : Aᵀ.mulVec d0 = 0 := by
        exact dotProduct_self_eq_zero.mp (by simpa [p] using hp_zero)
      have hq_d0_pos : 0 < q d0 := hpos d0 hd0_ne hd0_ker
      have hd0q_nonpos : q d0 ≤ 0 := hd0K.2
      exact (not_lt_of_ge hd0q_nonpos) hq_d0_pos
    let δ : ℝ := p d0
    have hδ_nonneg : 0 ≤ δ := by
      dsimp [δ, p, dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hp_d0_ne)
    obtain ⟨d1, _, hd1min⟩ :=
      hsphere_compact.exists_isMinOn ⟨d0, hd0K.1⟩ hq_cont.continuousOn
    let m : ℝ := q d1
    have hm_nonpos : m ≤ 0 := by
      have hm_le_d0 : m ≤ q d0 := isMinOn_iff.mp hd1min d0 hd0K.1
      exact le_trans hm_le_d0 hd0K.2
    let σ : ℝ := (1 - m) / δ
    have hσ_nonneg : 0 ≤ σ := by
      -- The minimum of `q` on the sphere is at most `q d0 ≤ 0`.
      dsimp [σ]
      apply div_nonneg
      linarith
      exact hδ_nonneg
    refine ⟨σ, hσ_nonneg, ?_⟩
    intro d hd_norm
    have hd_sphere : d ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      simpa [Metric.mem_sphere, dist_eq_norm] using hd_norm
    by_cases hqd : q d ≤ 0
    · have hδ_le : δ ≤ p d := isMinOn_iff.mp hd0min d ⟨hd_sphere, hqd⟩
      have hm_le_d : m ≤ q d := isMinOn_iff.mp hd1min d hd_sphere
      have hσ_mul_eq : σ * δ = 1 - m := by
        have hδ_ne : δ ≠ 0 := ne_of_gt hδ_pos
        calc
          σ * δ = ((1 - m) / δ) * δ := by rfl
          _ = 1 - m := by field_simp [hδ_ne]
      have hσ_mul_le : σ * δ ≤ σ * p d := mul_le_mul_of_nonneg_left hδ_le hσ_nonneg
      have hbound : 1 ≤ q d + σ * p d := by
        calc
          1 = m + σ * δ := by
            linarith [hσ_mul_eq]
          _ ≤ q d + σ * p d := by
            linarith [hm_le_d, hσ_mul_le]
      -- On the bad set, the penalty term is bounded below by a positive compactness gap.
      have hpenalty : 1 ≤ dotProduct d ((H + σ • (A * Aᵀ)).mulVec d) := by
        simpa [q, p, dotProduct_penaltyShift_mulVec] using hbound
      linarith
    · have hq_pos : 0 < q d := lt_of_not_ge hqd
      have hp_nonneg : 0 ≤ p d := by
        dsimp [p, dotProduct]
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hextra_nonneg : 0 ≤ σ * p d := mul_nonneg hσ_nonneg hp_nonneg
      have hpenalty : 0 < q d + σ * p d := by
        linarith
      -- Outside the bad set, the unshifted quadratic form is already strictly positive.
      simpa [q, p, dotProduct_penaltyShift_mulVec] using hpenalty

/-- For a symmetric real matrix `H`, strict positivity of its quadratic form on nonzero
vectors in `ker Aᵀ` implies that `H + σ A Aᵀ` is positive definite for some `σ ≥ 0`. -/
public theorem exists_nonneg_penalty_posDef_of_posOn_transposeKer
    (H : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (hHsymm : H.IsSymm)
    (hpos : ∀ d : Fin n → ℝ, d ≠ 0 → Aᵀ.mulVec d = 0 → 0 < dotProduct d (H.mulVec d)) :
    ∃ σ : ℝ, 0 ≤ σ ∧ (H + σ • (A * Aᵀ)).PosDef := by
  classical
  rcases subsingleton_or_nontrivial (Fin n → ℝ) with hPoint | hPoint
  · refine ⟨0, le_rfl, ?_⟩
    -- In the degenerate zero-dimensional case, every nonzero-vector obligation is vacuous.
    have hPos : H.PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos ((Matrix.isHermitian_iff_isSymm).2 hHsymm)
        (fun x hx ↦ False.elim (hx (hPoint.elim x 0)))
    simpa using hPos
  · obtain ⟨σ, hσ_nonneg, hSpherePos⟩ :=
      exists_nonneg_penalty_pos_on_unitSphere H A hpos (inst := hPoint)
    refine ⟨σ, hσ_nonneg, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
    · have hAAT_symm : (A * Aᵀ).IsSymm := by
        simp [Matrix.IsSymm, Matrix.transpose_mul]
      -- The penalty shift preserves symmetry because `A Aᵀ` is symmetric.
      exact (Matrix.isHermitian_iff_isSymm).2 <| hHsymm.add (hAAT_symm.smul σ)
    · intro x hx
      let M : Matrix (Fin n) (Fin n) ℝ := H + σ • (A * Aᵀ)
      let u : Fin n → ℝ := ‖x‖⁻¹ • x
      have hx_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hx_eq : ‖x‖ • u = x := by
        -- Recover the original vector from its normalized direction.
        simp [u, hx_norm_pos.ne', smul_smul]
      have hu_norm : ‖u‖ = 1 := by
        -- Normalizing a nonzero vector lands on the unit sphere.
        simp [u, norm_smul, norm_inv, hx_norm_pos.ne']
      have hu_pos : 0 < dotProduct u (M.mulVec u) := by
        simpa [M] using hSpherePos u hu_norm
      have hscale :
          dotProduct (‖x‖ • u) (M.mulVec (‖x‖ • u)) =
            ‖x‖ ^ (2 : ℕ) * dotProduct u (M.mulVec u) := by
        -- Separate the radial factor from the unit-sphere direction.
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
        ring
      have hscaled_pos : 0 < dotProduct (‖x‖ • u) (M.mulVec (‖x‖ • u)) := by
        have hnorm_sq_pos : 0 < ‖x‖ ^ (2 : ℕ) := by
          positivity
        have hprod_pos : 0 < ‖x‖ ^ (2 : ℕ) * dotProduct u (M.mulVec u) :=
          mul_pos hnorm_sq_pos hu_pos
        simpa [hscale] using hprod_pos
      -- Homogeneity transfers the unit-sphere positivity back to the original nonzero vector.
      simpa only [M, hx_eq, star_trivial] using hscaled_pos

end

end Matrix
