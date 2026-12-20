/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ContDiff.AffineCutoffBump

/-!
# Higher derivative bounds for scaled linear bumps

For a smooth compactly supported cutoff with support in the open unit ball,
the order-`m` Fréchet derivative of the associated scaled linear bump is
bounded everywhere by `K * ‖a‖ * ρ * (ρ⁻¹) ^ m`. The constant `K` depends only
on the cutoff and the derivative order. The estimate holds uniformly over
centers, linear coefficients `a` and positive scales `ρ`.
-/

public section

open scoped ContDiff

namespace AffineBump

/-- The iterated derivatives of an affine linear functional obey a scale-covariant
norm bound on a closed ball. -/
private theorem norm_iteratedFDeriv_inner_sub_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ) (x a z : E) (ρ : ℝ) (hρ : 0 < ρ) (hz : ‖z - x‖ ≤ ρ) :
    ‖iteratedFDeriv ℝ m (fun y ↦ inner ℝ a (y - x)) z‖ ≤
      ‖a‖ * ρ * (ρ⁻¹) ^ m := by
  have hderiv : fderiv ℝ (fun y : E ↦ inner ℝ a (y - x)) = fun _ ↦ innerSL ℝ a := by
    funext y
    have hsub : HasFDerivAt (fun w : E ↦ w - x)
        (ContinuousLinearMap.id ℝ E) y := by
      simpa only [id_eq] using (hasFDerivAt_id y).sub_const x
    have hinner := (innerSL ℝ a).hasFDerivAt.comp y hsub
    change fderiv ℝ ((innerSL ℝ a) ∘ fun w : E ↦ w - x) y = innerSL ℝ a
    simpa only [ContinuousLinearMap.comp_id] using hinner.fderiv
  cases m with
  | zero =>
      -- The zeroth derivative is bounded by Cauchy--Schwarz on the support ball.
      rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg a))
  | succ m =>
      cases m with
      | zero =>
          -- The first derivative is the Riesz functional associated to `a`.
          rw [norm_iteratedFDeriv_one, congrFun hderiv z, innerSL_apply_norm,
            pow_one]
          field_simp [hρ.ne']
          rfl
      | succ m =>
          -- Every derivative of order at least two of an affine map vanishes.
          have hzero : iteratedFDeriv ℝ (m + 2)
              (fun y : E ↦ inner ℝ a (y - x)) z = 0 := by
            rw [show m + 2 = (m + 1) + 1 by omega,
              iteratedFDeriv_succ_eq_comp_right, hderiv]
            rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
            ext v
            simp only [Function.comp_apply, Pi.zero_apply]
            rw [continuousMultilinearCurryRightEquiv_symm_apply']
            rfl
          rw [show m + 1 + 1 = m + 2 by omega, hzero, norm_zero]
          positivity

/-- For a smooth compactly supported cutoff `χ` with support inside the open unit ball,
the order-`m` derivative of a scaled linear bump is bounded by
`K * ‖a‖ * ρ * (ρ⁻¹)^m` for every center, coefficient `a`, positive scale `ρ`, and
evaluation point. The nonnegative constant `K` depends only on the cutoff and order. -/
theorem exists_norm_iteratedFDeriv_scaledLinearBump_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (χ : E → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχcompact : HasCompactSupport χ)
    (hχsupport : tsupport χ ⊆ Metric.ball 0 1) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : E) (ρ : ℝ) (a z : E), 0 < ρ →
      ‖iteratedFDeriv ℝ m (AffineBump.scaledLinearBump χ x ρ a) z‖ ≤
        K * ‖a‖ * ρ * (ρ⁻¹) ^ m := by
  classical
  let boundExists : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y,
      ‖iteratedFDeriv ℝ i χ y‖ ≤ B := fun i ↦
    hχcompact.exists_norm_iteratedFDeriv_le (hχ.of_le (mod_cast le_top))
  let B : ℕ → ℝ := fun i ↦ Classical.choose (boundExists i)
  have hBnonneg (i : ℕ) : 0 ≤ B i := (Classical.choose_spec (boundExists i)).1
  have hBbound (i : ℕ) (y : E) : ‖iteratedFDeriv ℝ i χ y‖ ≤ B i :=
    (Classical.choose_spec (boundExists i)).2 y
  let K : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i
  have hKnonneg : 0 ≤ K := by
    dsimp only [K]
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (Nat.cast_nonneg _) (hBnonneg i)
  refine ⟨K, hKnonneg, ?_⟩
  intro x ρ a z hρ
  by_cases hz : z ∈ tsupport (AffineBump.scaledLinearBump χ x ρ a)
  · have hzBall : z ∈ Metric.closedBall x ρ :=
      AffineBump.tsupport_scaledLinearBump_subset_closedBall
        χ hχsupport x ρ a hρ hz
    have hzNorm : ‖z - x‖ ≤ ρ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hzBall
    have hcutoffSmooth : ContDiff ℝ ∞ (fun y : E ↦ χ (ρ⁻¹ • (y - x))) := by
      fun_prop
    have hlinearSmooth : ContDiff ℝ ∞ (fun y : E ↦ inner ℝ a (y - x)) := by
      have hsub : ContDiff ℝ ∞ (fun y : E ↦ y - x) := contDiff_id.sub contDiff_const
      change ContDiff ℝ ∞ ((innerSL ℝ a) ∘ fun y : E ↦ y - x)
      exact (innerSL ℝ a).contDiff.comp hsub
    have hcutoffBound (i : ℕ) (y : E) :
        ‖iteratedFDeriv ℝ i (fun w : E ↦ χ (ρ⁻¹ • (w - x))) y‖ ≤
          B i * (ρ⁻¹) ^ i := by
      let A : E →L[ℝ] E := ρ⁻¹ • ContinuousLinearMap.id ℝ E
      have hA : ‖A‖ ≤ ρ⁻¹ := by
        calc
          ‖A‖ ≤ ‖ρ⁻¹‖ * ‖ContinuousLinearMap.id ℝ E‖ := by
            simpa only [A] using
              norm_smul_le (ρ⁻¹) (ContinuousLinearMap.id ℝ E)
          _ ≤ ρ⁻¹ * 1 := by
            rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
            exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
              (le_of_lt (inv_pos.mpr hρ))
          _ = ρ⁻¹ := mul_one _
      have hcomp := norm_iteratedFDeriv_comp_affine_le i χ A (-ρ⁻¹ • x)
        (hχ.of_le (mod_cast le_top)) y
      have hAffine : (fun w : E ↦ χ (ρ⁻¹ • (w - x))) =
          fun w : E ↦ χ (A w + -ρ⁻¹ • x) := by
        funext w
        congr 1
        calc
          ρ⁻¹ • (w - x) = ρ⁻¹ • w - ρ⁻¹ • x := smul_sub _ _ _
          _ = A w + -ρ⁻¹ • x := by
            simp only [A, smul_apply, ContinuousLinearMap.id_apply, sub_eq_add_neg,
              neg_smul]
      have hArgument : A y + -ρ⁻¹ • x = ρ⁻¹ • (y - x) := by
        calc
          A y + -ρ⁻¹ • x = ρ⁻¹ • y - ρ⁻¹ • x := by
            simp only [A, smul_apply, ContinuousLinearMap.id_apply, sub_eq_add_neg,
              neg_smul]
          _ = ρ⁻¹ • (y - x) := (smul_sub _ _ _).symm
      have hcomp' :
          ‖iteratedFDeriv ℝ i (fun w : E ↦ χ (ρ⁻¹ • (w - x))) y‖ ≤
            ‖iteratedFDeriv ℝ i χ (ρ⁻¹ • (y - x))‖ * ‖A‖ ^ i := by
        rw [hAffine]
        rw [hArgument] at hcomp
        exact hcomp
      calc
        ‖iteratedFDeriv ℝ i (fun w : E ↦ χ (ρ⁻¹ • (w - x))) y‖ ≤
            ‖iteratedFDeriv ℝ i χ (ρ⁻¹ • (y - x))‖ * ‖A‖ ^ i := hcomp'
        _ ≤ B i * (ρ⁻¹) ^ i := by
          exact mul_le_mul (hBbound i _) (pow_le_pow_left₀ (norm_nonneg A) hA i)
            (pow_nonneg (norm_nonneg A) i) (hBnonneg i)
    have hproduct := norm_iteratedFDeriv_mul_le hcutoffSmooth hlinearSmooth z
      (show m ≤ (∞ : ℕ∞ω) by exact_mod_cast le_top)
    have hbumpEq : AffineBump.scaledLinearBump χ x ρ a =
        fun y ↦ χ (ρ⁻¹ • (y - x)) * inner ℝ a (y - x) := by
      funext y
      exact AffineBump.scaledLinearBump_apply χ x ρ a y
    rw [hbumpEq]
    calc
      ‖iteratedFDeriv ℝ m
          (fun y ↦ χ (ρ⁻¹ • (y - x)) * inner ℝ a (y - x)) z‖ ≤
          ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y ↦ χ (ρ⁻¹ • (y - x))) z‖ *
            ‖iteratedFDeriv ℝ (m - i) (fun y ↦ inner ℝ a (y - x)) z‖ := hproduct
      _ ≤ ∑ i ∈ Finset.range (m + 1),
          ((m.choose i : ℝ) * B i) * (‖a‖ * ρ * (ρ⁻¹) ^ m) := by
        apply Finset.sum_le_sum
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hchoose : 0 ≤ (m.choose i : ℝ) := by positivity
        have hcut := hcutoffBound i z
        have hlin := norm_iteratedFDeriv_inner_sub_le (m - i) x a z ρ hρ hzNorm
        have hfirst : (m.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun y ↦ χ (ρ⁻¹ • (y - x))) z‖ ≤
              (m.choose i : ℝ) * (B i * (ρ⁻¹) ^ i) :=
          mul_le_mul_of_nonneg_left hcut hchoose
        have hfirstNonneg : 0 ≤ (m.choose i : ℝ) * (B i * (ρ⁻¹) ^ i) := by
          exact mul_nonneg hchoose
            (mul_nonneg (hBnonneg i) (pow_nonneg (le_of_lt (inv_pos.mpr hρ)) i))
        calc
          (m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y ↦ χ (ρ⁻¹ • (y - x))) z‖ *
              ‖iteratedFDeriv ℝ (m - i) (fun y ↦ inner ℝ a (y - x)) z‖ ≤
              (m.choose i : ℝ) * (B i * (ρ⁻¹) ^ i) *
                (‖a‖ * ρ * (ρ⁻¹) ^ (m - i)) := by
            exact mul_le_mul hfirst hlin (norm_nonneg _) hfirstNonneg
          _ = ((m.choose i : ℝ) * B i) * (‖a‖ * ρ * (ρ⁻¹) ^ m) := by
            calc
              (m.choose i : ℝ) * (B i * (ρ⁻¹) ^ i) *
                  (‖a‖ * ρ * (ρ⁻¹) ^ (m - i)) =
                  ((m.choose i : ℝ) * B i) * (‖a‖ * ρ) *
                    ((ρ⁻¹) ^ i * (ρ⁻¹) ^ (m - i)) := by ring
              _ = ((m.choose i : ℝ) * B i) * (‖a‖ * ρ * (ρ⁻¹) ^ m) := by
                rw [← pow_add, Nat.add_sub_of_le him]
                ring
      _ = K * ‖a‖ * ρ * (ρ⁻¹) ^ m := by
        rw [← Finset.sum_mul]
        simp only [K]
        ring
  · rw [iteratedFDeriv_eq_zero_of_notMem_tsupport _ m hz, norm_zero]
    positivity

end AffineBump
