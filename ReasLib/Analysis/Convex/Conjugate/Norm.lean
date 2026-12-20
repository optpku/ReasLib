/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Normed.Lp.CoordinateNorm
import ReasLib.Analysis.Convex.Conjugate.Affine
import ReasLib.Analysis.Convex.Conjugate.Lipschitz
import ReasLib.Analysis.Normed.Lp.Dual
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Normed.StrongDual
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Fenchel conjugates of norms and translated norms

The conjugate of a norm under the continuous dual pairing is the indicator
of the closed dual unit ball. For the finite coordinate sup norm, the dual
ball is the closed ℓ¹ unit ball. Translating the norm by a center adds the
pairing with that center to the indicator in the conjugate formula.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

@[expose] public section

universe u

noncomputable section

open Metric

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fenchel conjugate of the norm vanishes at every continuous real-linear functional
with norm at most one. -/
lemma normConjugate_eq_zero_of_norm_le_one
    {y : StrongDual ℝ E} (hy : ‖y‖ ≤ 1) :
    conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y = 0 := by
  -- Rewrite the conjugate into its defining supremum.
  rw [conjugate_function_apply]
  refine le_antisymm ?_ ?_
  · -- The dual norm inequality bounds every term in the range by `0`.
    refine sSup_le ?_
    rintro z ⟨x, rfl⟩
    have hyx_le : y x ≤ ‖x‖ := by
      calc
        y x ≤ ‖y x‖ := le_abs_self _
        _ ≤ ‖y‖ * ‖x‖ := ContinuousLinearMap.le_opNorm y x
        _ ≤ 1 * ‖x‖ := by
          gcongr
        _ = ‖x‖ := by ring
    change (((y x - ‖x‖ : ℝ) : EReal) ≤ 0)
    exact_mod_cast sub_nonpos.mpr hyx_le
  · -- Evaluating at the origin shows that the supremum is at least `0`.
    refine le_sSup ?_
    refine Set.mem_range.mpr ⟨0, ?_⟩
    simp

/-- Along a nonnegative integer multiple of a vector, the norm-conjugate integrand is
the same multiple of the evaluation gap, viewed in `EReal`. -/
private lemma normConjugateIntegrand_natSmul
    (y : StrongDual ℝ E) (x : E) (n : ℕ) :
    (y ((n : ℝ) • x) : EReal) - ‖(n : ℝ) • x‖ =
      ((((n : ℝ) * (y x - ‖x‖)) : ℝ) : EReal) := by
  -- Rewrite both the pairing and the norm on the ray into the same real normal form.
  have hn : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
  have hreal :
      y ((n : ℝ) • x) - ‖(n : ℝ) • x‖ = (n : ℝ) * (y x - ‖x‖) := by
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hn]
    ring
  exact_mod_cast hreal

/-- The Fenchel conjugate of the norm is positive infinity at every continuous real-linear
functional with norm greater than one. -/
lemma normConjugate_eq_top_of_one_lt_norm
    {y : StrongDual ℝ E} (hy : 1 < ‖y‖) :
    conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y = ⊤ := by
  -- Rewrite the conjugate into its defining supremum and then show the range is unbounded above.
  rw [conjugate_function_apply]
  rcases exists_eval_sub_norm_pos_of_one_lt_norm hy with ⟨x, hx⟩
  let δ : ℝ := y x - ‖x‖
  have hδ : 0 < δ := hx
  refine (sSup_eq_top).2 ?_
  intro b hb
  -- Pass from the finite `EReal` threshold `b` to a real threshold and outrun it along a ray.
  rcases EReal.lt_iff_exists_real_btwn.1 hb with ⟨r, hbr, _⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (r / δ)
  have hr_lt_scaled : r < (n : ℝ) * δ := by
    have hn' : r / δ < (n : ℝ) := by exact_mod_cast hn
    exact (div_lt_iff₀ hδ).1 hn'
  refine ⟨_, Set.mem_range.mpr ⟨(n : ℝ) • x, rfl⟩, ?_⟩
  calc
    b < (r : EReal) := hbr
    _ < (((n : ℝ) * δ : ℝ) : EReal) := by exact_mod_cast hr_lt_scaled
    _ = (y ((n : ℝ) • x) : EReal) - ‖(n : ℝ) • x‖ := by
      simpa [δ] using (normConjugateIntegrand_natSmul y x n).symm

/-- The Fenchel conjugate of the norm, restricted to the continuous dual, is the extended
indicator of its closed unit ball. -/
theorem norm_conjugate_eq_extendedIndicator_closedBall
    :
    (fun y : StrongDual ℝ E ↦ conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y) =
      δ_ (closedBall (0 : StrongDual ℝ E) 1) := by
  funext y
  by_cases hy : ‖y‖ ≤ 1
  · -- On the closed unit ball, the conjugate is `0`, matching the indicator value.
    have hmem : y ∈ closedBall (0 : StrongDual ℝ E) 1 :=
      mem_closedBall_zero_iff.mpr hy
    rw [normConjugate_eq_zero_of_norm_le_one hy, extendedIndicator_of_mem hmem]
  · -- Outside the closed unit ball, the conjugate is `⊤`, again matching the indicator.
    have hy' : 1 < ‖y‖ := lt_of_not_ge hy
    have hnot_mem : y ∉ closedBall (0 : StrongDual ℝ E) 1 := by
      simpa [mem_closedBall_zero_iff] using hy
    rw [normConjugate_eq_top_of_one_lt_norm hy', extendedIndicator_of_not_mem hnot_mem]

/-- At each continuous real-linear functional, the Fenchel conjugate of the norm equals
the extended indicator of the closed dual unit ball. -/
theorem norm_conjugate_apply_eq_extendedIndicator_closedBall
    (y : StrongDual ℝ E) :
    conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y =
      (δ_ (closedBall (0 : StrongDual ℝ E) 1)) y := by
  simpa using congrArg (fun f : StrongDual ℝ E → EReal ↦ f y)
    norm_conjugate_eq_extendedIndicator_closedBall

-- Proof sketch: combine
-- `norm_conjugate_apply_eq_extendedIndicator_closedBall` with the defining behavior of `δ_ C`,
-- then rewrite membership in the closed ball centered at `0` as the norm inequality `‖y‖ ≤ 1`.
/-- The conjugate of the norm is `0` on the dual closed unit ball and `∞` outside it. -/
theorem norm_conjugate_eq_if_norm_le_one
    (y : StrongDual ℝ E) :
    conjugate_function (fun x : E ↦ (‖x‖ : EReal)) y =
      if ‖y‖ ≤ 1 then (0 : EReal) else ⊤ := by
  rw [norm_conjugate_apply_eq_extendedIndicator_closedBall]
  by_cases hy : ‖y‖ ≤ 1
  · have hmem : y ∈ closedBall (0 : StrongDual ℝ E) 1 :=
      mem_closedBall_zero_iff.mpr hy
    simp [hmem, hy]
  · have hnot_mem : y ∉ closedBall (0 : StrongDual ℝ E) 1 := by
      simpa [mem_closedBall_zero_iff] using hy
    simp [hnot_mem, hy]

open scoped Matrix in
/-- The Fenchel conjugate of the coordinate sup norm is zero on the closed ℓ¹ unit
ball and positive infinity outside it. -/
theorem ERealConvex.fenchelConjugate_supNorm_eq_if_l1Norm_le_one {n : ℕ} :
    ERealConvex.fenchelConjugate (fun x : Fin n → ℝ => (‖x‖ : EReal)) =
      fun p => if l1Norm p ≤ 1 then (0 : EReal) else ⊤ := by
  funext p
  by_cases hp : l1Norm p ≤ 1
  · rw [ite_eq_left hp]
    apply le_antisymm
    · change ERealConvex.fenchelConjugate _ p ≤ ((0 : ℝ) : EReal)
      apply (fenchelConjugate_le_coe_iff_affine_le n _ p 0).2
      intro x
      have hpair : x ⬝ᵥ p ≤ ‖x‖ * l1Norm p := by
        simpa only [dotProduct, l1Norm_eq_sum_abs] using
          CoordinatePairing.dot_le_norm_mul_sum_abs x p
      have hle : x ⬝ᵥ p ≤ ‖x‖ :=
        hpair.trans (by simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg x))
      simpa using (EReal.coe_le_coe_iff.mpr hle)
    · have hz : ((dotProduct (0 : Fin n → ℝ) p : ℝ) : EReal) -
          (‖(0 : Fin n → ℝ)‖ : EReal) ≤
          ERealConvex.fenchelConjugate (fun x : Fin n → ℝ => (‖x‖ : EReal)) p :=
        le_sSup ⟨0, rfl⟩
      simpa using hz
  · rw [ite_eq_right hp]
    have hLip : ERealFunction.HasLipschitzBound (fun x : Fin n → ℝ => (‖x‖ : EReal)) 1 := by
      intro z x
      simpa using abs_norm_sub_norm_le z x
    apply ERealConvex.fenchelConjugate_eq_top_of_lipschitzBound_lt_l1
      (fun _ => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩) zero_le_one hLip p
    change 1 < l1Norm p
    exact lt_of_not_ge hp

/-- The Fenchel conjugate of the translated coordinate sup norm `x ↦ ‖x - a‖`
is the indicator of the closed ℓ¹ unit ball plus the pairing with `a`. -/
theorem ERealConvex.fenchelConjugate_norm_sub_eq_indicator_add_dot {n : ℕ} (a : Fin n → ℝ) :
    ERealConvex.fenchelConjugate (fun x => ((‖x - a‖ : ℝ) : EReal)) =
      fun xStar : Fin n → ℝ =>
        (if l1Norm xStar ≤ (1 : ℝ) then (0 : EReal) else (⊤ : EReal)) +
          ((dotProduct a xStar : ℝ) : EReal) := by
  funext xStar
  calc
    _ = ERealConvex.fenchelConjugate (fun x : Fin n → ℝ => (‖x‖ : EReal)) xStar +
        ((dotProduct a xStar : ℝ) : EReal) :=
      congrFun (ERealConvex.fenchelConjugate_translate
        (fun x : Fin n → ℝ => (‖x‖ : EReal)) a) xStar
    _ = _ := congrArg (fun r => r + ((dotProduct a xStar : ℝ) : EReal))
      (congrFun ERealConvex.fenchelConjugate_supNorm_eq_if_l1Norm_le_one xStar)
