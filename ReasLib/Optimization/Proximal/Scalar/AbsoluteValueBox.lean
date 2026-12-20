/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Scalar.Linear
public import ReasLib.Optimization.Proximal.Operators.SoftThresholding
public import ReasLib.Optimization.Proximal.Radial
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.ProperFunction
public import ReasLib.Analysis.Convex.Distance
public import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.Basic.Real.Sign

/-!
# Proximal mapping of absolute value on a symmetric interval

The scalar penalty combines `λ |·|` with the extended indicator of a
symmetric interval of radius `α`. Its unique proximal point is obtained by
soft thresholding and clipping the resulting magnitude at `α`, keeping the
input sign. An infinite radius gives ordinary soft thresholding. The proof
reduces the minimization to the nonnegative radial variable.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section


/-- The scalar absolute-value box penalty `x ↦ λ |x| + δ_{[-α, α]}(x)`. -/
def absoluteValueBoxPenalty (lam : NNReal) (α : ENNReal) : ℝ → EReal :=
  fun t ↦ ((lam : ℝ) * |t| : ℝ) + extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t

/-- Evaluating `absoluteValueBoxPenalty lam α` gives the scalar value `λ |x|` plus the symmetric
box indicator. -/
@[simp] theorem absoluteValueBoxPenalty_apply (lam : NNReal) (α : ENNReal) (x : ℝ) :
    absoluteValueBoxPenalty lam α x =
      ((lam : ℝ) * |x| : ℝ) + extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} x :=
  rfl

/-- Evaluating the interval indicator at `|t|` matches the symmetric-box
indicator at `t`. -/
private theorem extendedIndicator_nonnegativeIntervalAbs_eq_absoluteValueBoxIndicator
    (α : ENNReal) (t : ℝ) :
    extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} |t| =
      extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t := by
  -- Both indicators are controlled by the same membership condition `ENNReal.ofReal |t| ≤ α`.
  by_cases ht : ENNReal.ofReal |t| ≤ α
  · have hmem :
        |t| ∈ {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} := by
        refine ⟨abs_nonneg t, ?_⟩
        have hmemE : (((ENNReal.ofReal |t| : ENNReal) : EReal)) ≤ (α : EReal) := by
          exact_mod_cast ht
        simpa using hmemE
    calc
      extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} |t| = 0 :=
        extendedIndicator_of_mem hmem
      _ =
          extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t := by
            simp [extendedIndicator, ht]
  · have hnot_mem :
        |t| ∉ {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} := by
        intro hmem
        have hmemE : (((ENNReal.ofReal |t| : ENNReal) : EReal)) ≤ (α : EReal) := by
          simpa using hmem.2
        exact ht (by exact_mod_cast hmemE)
    calc
      extendedIndicator {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} |t| = ⊤ :=
        extendedIndicator_of_not_mem hnot_mem
      _ =
          extendedIndicator {y : ℝ | ENNReal.ofReal |y| ≤ α} t := by
            simp [extendedIndicator, ht]

/-- The symmetric absolute-value box penalty is the radial lift of the
scalar truncated-linear profile on the nonnegative half-line. -/
private theorem absoluteValueBoxPenalty_eq_truncatedLinearPenalty_comp_abs
    (lam : NNReal) (α : ENNReal) :
    absoluteValueBoxPenalty lam α = truncated_linear_penalty (lam : ℝ) α ∘ abs := by
  funext t
  -- Unfold both owners and rewrite the indicator through the absolute value.
  simp [absoluteValueBoxPenalty, truncated_linear_penalty, Function.comp_apply,
    extendedIndicator_nonnegativeIntervalAbs_eq_absoluteValueBoxIndicator, add_comm]

/-- The scalar truncated-linear profile is proper, lower semicontinuous,
and convex on the extended real line. -/
private theorem truncatedLinearPenalty_proper_closed_convex
    (lam : NNReal) (α : ENNReal) :
    IsProperExtendedRealFunction (truncated_linear_penalty (lam : ℝ) α) ∧
      LowerSemicontinuous (truncated_linear_penalty (lam : ℝ) α) ∧
      is_convex_function (truncated_linear_penalty (lam : ℝ) α) := by
  let C : Set ℝ := {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)}
  have hC_closed : IsClosed C := by
    -- The scalar feasible set is either `[0, ∞)` or `[0, α.toReal]`.
    by_cases hα : α = ⊤
    · simpa [C, hα] using! isClosed_Ici (a := (0 : ℝ))
    · have hC_eq : C = Set.Icc (0 : ℝ) α.toReal := by
        ext y
        constructor
        · intro hy
          refine ⟨hy.1, ?_⟩
          have hy' : (((ENNReal.ofReal y : ENNReal) : EReal)) ≤ (α : EReal) := by
            simpa [hy.1] using hy.2
          have hy'' : ENNReal.ofReal y ≤ α := by
            exact_mod_cast hy'
          exact (ENNReal.ofReal_le_iff_le_toReal hα).1 hy''
        · intro hy
          refine ⟨hy.1, ?_⟩
          have hy' : ENNReal.ofReal y ≤ α :=
            ENNReal.ofReal_le_of_le_toReal hy.2
          have hy'' : (((ENNReal.ofReal y : ENNReal) : EReal)) ≤ (α : EReal) := by
            exact_mod_cast hy'
          simpa [hy.1] using hy''
      rw [hC_eq]
      exact isClosed_Icc
  have hC_convex : Convex ℝ C := by
    -- The same geometric description gives convexity of the feasible interval.
    by_cases hα : α = ⊤
    · simpa [C, hα] using! convex_Ici (0 : ℝ)
    · have hC_eq : C = Set.Icc (0 : ℝ) α.toReal := by
        ext y
        constructor
        · intro hy
          refine ⟨hy.1, ?_⟩
          have hy' : (((ENNReal.ofReal y : ENNReal) : EReal)) ≤ (α : EReal) := by
            simpa [hy.1] using hy.2
          have hy'' : ENNReal.ofReal y ≤ α := by
            exact_mod_cast hy'
          exact (ENNReal.ofReal_le_iff_le_toReal hα).1 hy''
        · intro hy
          refine ⟨hy.1, ?_⟩
          have hy' : ENNReal.ofReal y ≤ α :=
            ENNReal.ofReal_le_of_le_toReal hy.2
          have hy'' : (((ENNReal.ofReal y : ENNReal) : EReal)) ≤ (α : EReal) := by
            exact_mod_cast hy'
          simpa [hy.1] using hy''
      rw [hC_eq]
      exact convex_Icc (0 : ℝ) α.toReal
  have heff :
      effective_domain (truncated_linear_penalty (lam : ℝ) α) = C := by
    ext y
    rw [mem_effective_domain]
    by_cases hy : y ∈ C
    · rw [truncated_linear_penalty, Pi.add_apply, extendedIndicator_of_mem hy]
      simpa [hy] using (EReal.coe_lt_top ((lam : ℝ) * y))
    · rw [truncated_linear_penalty, Pi.add_apply, extendedIndicator_of_not_mem hy]
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      simp [hy]
  have hproper : IsProperExtendedRealFunction (truncated_linear_penalty (lam : ℝ) α) := by
    refine ⟨?_, ?_⟩
    · intro y
      by_cases hy : y ∈ C
      · rw [truncated_linear_penalty, Pi.add_apply, extendedIndicator_of_mem hy]
        simpa using (EReal.coe_ne_bot ((lam : ℝ) * y))
      · rw [truncated_linear_penalty, Pi.add_apply, extendedIndicator_of_not_mem hy]
        rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        simp
    · -- The feasible interval always contains `0`, so the effective domain is nonempty.
      refine ⟨0, ?_⟩
      rw [mem_effective_domain, truncated_linear_penalty, Pi.add_apply]
      have hzero_mem : (0 : ℝ) ∈ C := by
        refine ⟨le_rfl, ?_⟩
        simpa using
          (show (((0 : ENNReal) : EReal)) ≤ (α : EReal) by
            exact_mod_cast (show (0 : ENNReal) ≤ α from bot_le))
      rw [extendedIndicator_of_mem hzero_mem]
      simp
  have hcont :
      ContinuousOn (truncated_linear_penalty (lam : ℝ) α)
        (effective_domain (truncated_linear_penalty (lam : ℝ) α)) := by
    -- On the effective domain, the indicator vanishes and only the affine term remains.
    rw [heff]
    have hlin :
        Continuous fun y : ℝ ↦ (((lam : ℝ) * y : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp (continuous_const.mul continuous_id)
    refine hlin.continuousOn.congr ?_
    intro y hy
    simp [truncated_linear_penalty, C, hy]
  have hclosed : LowerSemicontinuous (truncated_linear_penalty (lam : ℝ) α) := by
    -- Closedness follows from continuity on the closed effective domain.
    exact lowerSemicontinuous_of_continuousOn_effective_domain
      (truncated_linear_penalty (lam : ℝ) α) hcont (by simpa [heff] using hC_closed)
  have hconvex : is_convex_function (truncated_linear_penalty (lam : ℝ) α) := by
    -- The profile is the sum of the convex interval indicator and the affine term.
    have hind : is_convex_function (δ_ C) :=
      extendedIndicator_isConvexFunction_of_convex C hC_convex
    have hlin :
        is_convex_function (fun y : ℝ ↦ (((lam : ℝ) * y : ℝ) : EReal)) := by
      refine Function.toEReal_isConvexFunction ?_
      refine ⟨convex_univ, ?_⟩
      intro x _ y _ a b ha hb hab
      change (lam : ℝ) * (a * x + b * y) ≤ a * ((lam : ℝ) * x) + b * ((lam : ℝ) * y)
      nlinarith
    simpa [truncated_linear_penalty, C, Function.toEReal, Pi.add_apply] using
      is_convex_function_pointwise_add hind hlin
        (fun y ↦ by
          by_cases hy : y ∈ C <;> simp [extendedIndicator, hy])
        (fun y ↦ by exact EReal.coe_ne_bot _)
  exact ⟨hproper, hclosed, hconvex⟩

/-- The scalar truncated linear profile is `⊤` on the negative ray. -/
private theorem truncatedLinearPenalty_eq_top_of_neg
    (lam : NNReal) (α : ENNReal) {t : ℝ} (ht : t < 0) :
    truncated_linear_penalty (lam : ℝ) α t = ⊤ := by
  -- Negative radii lie outside the feasible interval, so the indicator forces `⊤`.
  have ht_mem :
      t ∉ {y : ℝ | 0 ≤ y ∧ (y : EReal) ≤ (α : EReal)} := by
    intro h
    exact ht.not_ge h.1
  rw [truncated_linear_penalty, Pi.add_apply, extendedIndicator_of_not_mem ht_mem]
  exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)

/-- For a nonzero scalar, radial lifting reduces to multiplication by `Real.sign`. -/
private theorem div_abs_mul_eq_mul_realSign
    {x a : ℝ} (hx : x ≠ 0) :
    (a / |x|) * x = a * Real.sign x := by
  -- Normalize the ray factor through the identity `x / |x| = sign x`.
  have hsign : x / |x| = Real.sign x := by
    obtain hxneg | hxpos := lt_or_gt_of_ne hx
    · rw [abs_of_neg hxneg, Real.sign_of_neg hxneg]
      field_simp [hxneg.ne]
    · rw [abs_of_pos hxpos, Real.sign_of_pos hxpos]
      field_simp [hxpos.ne']
  calc
    (a / |x|) * x = a * (x / |x|) := by
      rw [div_eq_mul_inv, mul_assoc, mul_comm (|x|⁻¹) x, ← div_eq_mul_inv]
    _ = a * Real.sign x := by rw [hsign]

/-- The proximal mapping of the scalar penalty `x ↦ λ |x| + δ_{[-α, α]}(x)`, the proximal mapping at
`x` is the singleton containing the clipped soft-threshold value. -/
theorem prox_absolute_value_box_penalty_eq_singleton
    (lam : NNReal) (α : ENNReal) (x : ℝ) :
    prox[absoluteValueBoxPenalty lam α] x =
      {if α = ⊤ then
         soft_thresholding (lam : ℝ) x
       else
         min |soft_thresholding (lam : ℝ) x| α.toReal * Real.sign x} := by
  -- Rewrite the box penalty as a radial lift and transport the scalar proximal singleton.
  let g : ℝ → EReal := truncated_linear_penalty (lam : ℝ) α
  have hcomp : absoluteValueBoxPenalty lam α = g ∘ abs := by
    simpa [g] using absoluteValueBoxPenalty_eq_truncatedLinearPenalty_comp_abs lam α
  rcases truncatedLinearPenalty_proper_closed_convex lam α with ⟨hproper, hclosed, hconvex⟩
  have hdom : ∀ t : ℝ, t < 0 → g t = ⊤ := by
    intro t ht
    simpa [g] using truncatedLinearPenalty_eq_top_of_neg lam α ht
  by_cases hx : x = 0
  · subst x
    have hscalar0 : prox[g] 0 = {0} := by
      simpa [g] using prox_truncated_linear_penalty_eq_singleton (lam : ℝ) α 0
    have hzero :
        prox[absoluteValueBoxPenalty lam α] 0 = {u : ℝ | |u| ∈ prox[g] 0} := by
      calc
        prox[absoluteValueBoxPenalty lam α] 0 = prox[g ∘ abs] 0 := by
          exact congrArg (fun h : ℝ → EReal ↦ prox[h] 0) hcomp
        _ = {u : ℝ | |u| ∈ prox[g] 0} := by
          simpa [Real.norm_eq_abs] using!
            prox_norm_composition_at_zero (g := g) (hproper := hproper) (hclosed := hclosed)
              (hconvex := hconvex) (hdom := hdom)
    calc
      prox[absoluteValueBoxPenalty lam α] 0 = {u : ℝ | |u| ∈ prox[g] 0} := hzero
      _ = {0} := by
        rw [hscalar0]
        ext u
        simp
      _ = {if α = ⊤ then
             soft_thresholding (lam : ℝ) (0 : ℝ)
           else
             min |soft_thresholding (lam : ℝ) (0 : ℝ)| α.toReal * Real.sign (0 : ℝ)} := by
        rw [Set.singleton_eq_singleton_iff]
        by_cases hα : α = ⊤ <;> simp [hα, soft_thresholding_apply]
  · have hnonzero :
        prox[absoluteValueBoxPenalty lam α] x =
          (fun t : ℝ ↦ (t / |x|) * x) '' prox[g] |x| := by
      calc
        prox[absoluteValueBoxPenalty lam α] x = prox[g ∘ abs] x := by
          exact congrArg (fun h : ℝ → EReal ↦ prox[h] x) hcomp
        _ = (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[g] ‖x‖ := by
          simpa [Real.norm_eq_abs] using!
            prox_norm_composition_of_ne_zero (g := g) (hproper := hproper) (hclosed := hclosed)
              (hconvex := hconvex) (hdom := hdom) hx
        _ = (fun t : ℝ ↦ (t / |x|) * x) '' prox[g] |x| := by
          simp [Real.norm_eq_abs, smul_eq_mul]
    by_cases hα : α = ⊤
    · have hscalar :
          prox[g] |x| = {max (|x| - (lam : ℝ)) 0} := by
        simpa [g, hα] using prox_truncated_linear_penalty_eq_singleton (lam : ℝ) α |x|
      have hvalue :
          ((max (|x| - (lam : ℝ)) 0) / |x|) * x = soft_thresholding (lam : ℝ) x := by
        calc
          ((max (|x| - (lam : ℝ)) 0) / |x|) * x =
              max (|x| - (lam : ℝ)) 0 * Real.sign x := by
                simpa using
                  (div_abs_mul_eq_mul_realSign (x := x)
                    (a := max (|x| - (lam : ℝ)) 0) hx)
          _ = |soft_thresholding (lam : ℝ) x| * Real.sign x := by
                rw [Real.abs_soft_thresholding]
          _ = soft_thresholding (lam : ℝ) x := (Real.abs_soft_thresholding_mul_sign lam x)
      rw [hnonzero, hscalar, Set.image_singleton, hvalue]
      simp [hα]
    · have hscalar :
          prox[g] |x| = {min (max (|x| - (lam : ℝ)) 0) α.toReal} := by
        simpa [g, hα] using prox_truncated_linear_penalty_eq_singleton (lam : ℝ) α |x|
      have hvalue :
          ((min (max (|x| - (lam : ℝ)) 0) α.toReal) / |x|) * x =
            min |soft_thresholding (lam : ℝ) x| α.toReal * Real.sign x := by
        calc
          ((min (max (|x| - (lam : ℝ)) 0) α.toReal) / |x|) * x =
              min (max (|x| - (lam : ℝ)) 0) α.toReal * Real.sign x := by
                simpa using
                  (div_abs_mul_eq_mul_realSign (x := x)
                    (a := min (max (|x| - (lam : ℝ)) 0) α.toReal) hx)
          _ = min |soft_thresholding (lam : ℝ) x| α.toReal * Real.sign x := by
                rw [Real.abs_soft_thresholding]
      rw [hnonzero, hscalar, Set.image_singleton, hvalue]
      simp [hα]
