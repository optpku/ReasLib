/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Adjoint
import Mathlib.Algebra.Order.Pi
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjoint of a linear-programming perturbation

The perturbation bifunction assigns the linear objective to nonnegative vectors
satisfying `b - A x ≤ u` and takes the value `⊤` outside that region. Its
adjoint at `(q, p)` equals `p ⬝ᵥ b` when `p ≥ 0` and `c - Aᵀ p - q ≥ 0`.
A negative component of either vector gives an unbounded infimum, with adjoint
value `⊥`.
-/

@[expose] public section

open Matrix Classical

namespace LinearProgramming

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The objective of a linear program at right-hand-side perturbation `u`, extended by
`⊤` outside the nonnegative vectors satisfying `b - A *ᵥ x ≤ u`. -/
noncomputable def perturbationBifunction (c : κ → ℝ) (b : ι → ℝ) (A : Matrix ι κ ℝ)
    (u : ι → ℝ) (x : κ → ℝ) : EReal :=
  if 0 ≤ x ∧ b - A *ᵥ x ≤ u then (c ⬝ᵥ x : ℝ) else ⊤

private theorem exists_nonneg_lt_affine_threshold (a s r : ℝ) (hs : s < 0) :
    ∃ t : ℝ, 0 ≤ t ∧ a + t * s < r := by
  let t := |(a - r) / (-s)| + 1
  have hs' : 0 < -s := neg_pos.mpr hs
  have ht : (a - r) / (-s) < t := lt_of_le_of_lt (le_abs_self _) (by dsimp [t]; linarith)
  have hmul := (div_lt_iff₀ hs').mp ht
  exact ⟨t, by dsimp [t]; linarith [abs_nonneg ((a - r) / (-s))], by linarith⟩

private theorem perturbationIntegrand_at_slack (c q : κ → ℝ) (b p v : ι → ℝ)
    (A : Matrix ι κ ℝ) (x : κ → ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v) :
    perturbationBifunction c b A (b - A *ᵥ x + v) x -
        ((q ⬝ᵥ x : ℝ) : EReal) + ((p ⬝ᵥ (b - A *ᵥ x + v) : ℝ) : EReal) =
      (((p ⬝ᵥ b + p ⬝ᵥ v + (c - Aᵀ *ᵥ p - q) ⬝ᵥ x : ℝ)) : EReal) := by
  have hfeas : b - A *ᵥ x ≤ b - A *ᵥ x + v :=
    fun i ↦ le_add_of_nonneg_right (hv i)
  rw [perturbationBifunction, ite_eq_left ⟨hx, hfeas⟩, ← EReal.coe_sub, ← EReal.coe_add]
  congr 1
  rw [dotProduct_add, dotProduct_sub, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    transpose_transpose, sub_dotProduct, sub_dotProduct]
  ring

variable [DecidableEq ι] [DecidableEq κ]

/-- The adjoint of a perturbed linear program at dual coordinates `q, p` equals
`p ⬝ᵥ b` when the multiplier and reduced costs are nonnegative. Otherwise the adjoint
is `⊥`. -/
theorem adjoint_perturbationBifunction (c : κ → ℝ) (b : ι → ℝ) (A : Matrix ι κ ℝ)
    (q : κ → ℝ) (p : ι → ℝ) :
    Bifunction.adjoint (perturbationBifunction c b A)
        (dotProductEquiv ℝ κ q) (dotProductEquiv ℝ ι p) =
      if 0 ≤ p ∧ q ≤ c - Aᵀ *ᵥ p then ((p ⬝ᵥ b : ℝ) : EReal) else ⊥ := by
  classical
  rw [Bifunction.adjoint]
  simp only [dotProductEquiv_apply_apply]
  by_cases hdual : 0 ≤ p ∧ q ≤ c - Aᵀ *ᵥ p
  · rw [ite_eq_left hdual]
    refine le_antisymm ?_ (le_iInf ?_)
    · simpa [perturbationBifunction] using
        (iInf_le (fun z : (ι → ℝ) × (κ → ℝ) ↦
          perturbationBifunction c b A z.1 z.2 - ((q ⬝ᵥ z.2 : ℝ) : EReal) +
            ((p ⬝ᵥ z.1 : ℝ) : EReal)) (b, 0))
    · rintro ⟨u, x⟩
      by_cases hfeas : 0 ≤ x ∧ b - A *ᵥ x ≤ u
      · let v := u - (b - A *ᵥ x)
        have hv : 0 ≤ v := fun i ↦ sub_nonneg.mpr (hfeas.2 i)
        have hu : b - A *ᵥ x + v = u := by dsimp [v]; abel
        simp only [← hu] at ⊢
        rw [perturbationIntegrand_at_slack c q b p v A x hfeas.1 hv]
        have hcost : 0 ≤ c - Aᵀ *ᵥ p - q := fun j ↦ sub_nonneg.mpr (hdual.2 j)
        exact_mod_cast (show p ⬝ᵥ b ≤ p ⬝ᵥ b + p ⬝ᵥ v + (c - Aᵀ *ᵥ p - q) ⬝ᵥ x from by
          linarith [dotProduct_nonneg_of_nonneg hdual.1 hv,
            dotProduct_nonneg_of_nonneg hcost hfeas.1])
      · rw [perturbationBifunction, ite_eq_right hfeas]
        simp
  · rw [ite_eq_right hdual, EReal.eq_bot_iff_forall_lt]
    intro r
    have hlt (x : κ → ℝ) (v : ι → ℝ) (hx : 0 ≤ x) (hv : 0 ≤ v)
        (hr : p ⬝ᵥ b + p ⬝ᵥ v + (c - Aᵀ *ᵥ p - q) ⬝ᵥ x < r) :
        (⨅ z : (ι → ℝ) × (κ → ℝ), perturbationBifunction c b A z.1 z.2 -
          ((q ⬝ᵥ z.2 : ℝ) : EReal) + ((p ⬝ᵥ z.1 : ℝ) : EReal)) < (r : EReal) := by
      refine (iInf_le _ (b - A *ᵥ x + v, x)).trans_lt ?_
      rw [perturbationIntegrand_at_slack c q b p v A x hx hv]
      exact_mod_cast hr
    by_cases hp : 0 ≤ p
    · have hq : ¬ q ≤ c - Aᵀ *ᵥ p := fun hq ↦ hdual ⟨hp, hq⟩
      obtain ⟨j, hj⟩ := not_forall.mp hq
      have hs : (c - Aᵀ *ᵥ p - q) j < 0 := sub_neg.mpr (lt_of_not_ge hj)
      obtain ⟨t, ht, hr⟩ := exists_nonneg_lt_affine_threshold (p ⬝ᵥ b) _ r hs
      exact hlt (Pi.single j t) 0 (Pi.single_nonneg.mpr ht) le_rfl
        (by simpa [dotProduct_single, mul_comm] using hr)
    · obtain ⟨i, hi⟩ := not_forall.mp hp
      obtain ⟨t, ht, hr⟩ := exists_nonneg_lt_affine_threshold (p ⬝ᵥ b) _ r (lt_of_not_ge hi)
      exact hlt 0 (Pi.single i t) le_rfl (Pi.single_nonneg.mpr ht)
        (by simpa [dotProduct_single, mul_comm] using hr)

end LinearProgramming
