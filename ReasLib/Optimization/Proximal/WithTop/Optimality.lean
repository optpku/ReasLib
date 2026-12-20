/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.WithTopFunction
public import ReasLib.Optimization.Proximal.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Optimality inequalities for WithTop proximal minimizers

For a proper `WithTop ℝ` objective, a proximal minimizer `p` at center
`x` has finite value. Comparing quadratic penalties gives a global
lower bound on the objective with affine slope `t • (x - p)` and a
quadratic error. For a convex objective and a nonnegative parameter,
comparison along segments gives the affine support inequality on the
effective domain.
-/

public section

/-- A proximal minimizer for a convex penalty supports the penalty
with slope `t • (x - p)` at the minimizer `p`. -/
theorem Moreau.add_inner_le_of_mem_prox_of_convex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : E → WithTop ℝ}
    (hConvex : Convex ℝ {q : E × ℝ | σ q.1 ≤ WithTop.some q.2}) {t : ℝ} (ht : 0 ≤ t)
    {p v x : E} (hp : p ∈ Moreau.prox σ t x) (hv : v ∈ withTopEffectiveDomain σ) :
    σ p + ↑(t * inner ℝ (p - v) (p - x)) ≤ σ v := by
  -- The finite competitor forces the minimizer's value to be finite as well.
  have hMin := isMinOn_univ_iff.mp (Moreau.mem_prox_iff.mp hp)
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (mem_withTopEffectiveDomain_iff.mp hv))
  have hpFinite : σ p ≠ ⊤ := by
    intro hpTop
    have hCompare := hMin v
    rw [Moreau.objective_apply, Moreau.objective_apply, hpTop, ← hb, WithTop.top_add,
      ← WithTop.coe_add] at hCompare
    exact (not_le_of_gt (WithTop.coe_lt_top _)) hCompare
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hpFinite
  have hpa : (p, a) ∈ {q : E × ℝ | σ q.1 ≤ WithTop.some q.2} := ha.ge
  have hvb : (v, b) ∈ {q : E × ℝ | σ q.1 ≤ WithTop.some q.2} := hb.ge
  let C := (t / 2) * ‖v - p‖ ^ 2
  have hC : 0 ≤ C := mul_nonneg (div_nonneg ht two_pos.le) (sq_nonneg _)
  -- Use an arbitrarily short segment step; after division its quadratic error tends to zero.
  have hSupport : a ≤ b + t * inner ℝ (v - p) (p - x) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let l := min 1 (ε / (1 + C))
    have hDenom : 0 < 1 + C := add_pos_of_pos_of_nonneg zero_lt_one hC
    have hl : 0 < l := lt_min one_pos (div_pos hε hDenom)
    have hlOne : l ≤ 1 := min_le_left _ _
    have hError : l * C ≤ ε := calc
      l * C ≤ l * (1 + C) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hl.le
      _ ≤ ε := (le_div_iff₀ hDenom).mp (min_le_right _ _)
    let w := (1 - l) • p + l • v
    have hEpi := hConvex hpa hvb (sub_nonneg.mpr hlOne) hl.le (sub_add_cancel 1 l)
    have hValue : σ w ≤ ↑((1 - l) * a + l * b) := hEpi
    have hCompare : a + (t / 2) * ‖p - x‖ ^ 2 ≤
        (1 - l) * a + l * b + (t / 2) * ‖w - x‖ ^ 2 := by
      refine WithTop.coe_le_coe.mp ?_
      rw [WithTop.coe_add, WithTop.coe_add, ha, ← Moreau.objective_apply]
      exact (hMin w).trans (add_le_add_left hValue _)
    have hShift : w - x = l • (v - p) + (p - x) := by
      dsimp [w]
      module
    have hQuad : (t / 2) * ‖w - x‖ ^ 2 = (t / 2) * ‖p - x‖ ^ 2 +
        l * (t * inner ℝ (v - p) (p - x)) + l * (l * C) := by
      rw [hShift, norm_add_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      dsimp [C]
      ring
    rw [hQuad] at hCompare
    have hFactored : l * a ≤ l * (b + t * inner ℝ (v - p) (p - x) + l * C) := by
      linarith only [hCompare]
    exact ((mul_le_mul_iff_right₀ hl).mp hFactored).trans (add_le_add_right hError _)
  -- Reverse the displacement and lift the resulting real inequality once.
  rw [← ha, ← hb, ← WithTop.coe_add, WithTop.coe_le_coe]
  have hInner : inner ℝ (v - p) (p - x) = -inner ℝ (p - v) (p - x) := by
    rw [← neg_sub p v, inner_neg_left]
  rw [hInner, mul_neg] at hSupport
  exact le_sub_iff_add_le.mp hSupport

open scoped RealInnerProductSpace

/-- A proximal minimizer of a proper objective has finite value
and a global affine lower support with a quadratic error. -/
theorem Moreau.quadratic_support_of_mem_prox {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {σ : E → WithTop ℝ} {t : ℝ} {a u : E}
    (hProper : WithTop.IsProper σ) (hu : u ∈ Moreau.prox σ t a) :
    σ u < ⊤ ∧ ∀ w, σ u + ↑(⟪t • (a - u), w - u⟫ - (t / 2) * ‖w - u‖ ^ 2 : ℝ) ≤ σ w := by
  -- Compare with a finite competitor to see that the minimizer has finite value.
  have hMin := isMinOn_univ_iff.mp (Moreau.mem_prox_iff.mp hu)
  obtain ⟨v, hv⟩ := hProper
  have hvFinite : Moreau.objective σ (t / 2) a v < ⊤ := by
    rw [Moreau.objective_apply, WithTop.add_lt_top]
    exact ⟨hv, WithTop.coe_lt_top _⟩
  have huFinite := (hMin v).trans_lt hvFinite
  rw [Moreau.objective_apply, WithTop.add_lt_top] at huFinite
  refine ⟨huFinite.1, fun w ↦ ?_⟩
  -- Expanding the penalty difference gives the lower support, even at infinite competitors.
  have hsplit : w - a = (w - u) + (u - a) := (sub_add_sub_cancel w u a).symm
  have hneg : u - a = -(a - u) := (neg_sub a u).symm
  have hinner : ⟪w - u, u - a⟫ = -⟪a - u, w - u⟫ := by
    rw [real_inner_comm (u - a) (w - u), hneg, inner_neg_left]
  have hpenalty : (t / 2) * ‖u - a‖ ^ 2 - (t / 2) * ‖w - a‖ ^ 2 =
      ⟪t • (a - u), w - u⟫ - (t / 2) * ‖w - u‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, hinner, real_inner_smul_left]
    ring
  have hw := hMin w
  simp only [Moreau.objective_apply] at hw
  let P : ℝ := (t / 2) * ‖w - a‖ ^ 2
  have hcancel : σ w + (P : WithTop ℝ) + ((-P : ℝ) : WithTop ℝ) = σ w := by
    rw [add_assoc, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero, add_zero]
  have hbound := (add_le_add_left hw ((-P : ℝ) : WithTop ℝ)).trans_eq hcancel
  rw [← hpenalty, sub_eq_add_neg, WithTop.coe_add, ← add_assoc]
  exact hbound
