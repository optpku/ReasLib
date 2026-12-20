/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import ReasLib.Optimization.Proximal.Operators.SoftThresholding
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Tactic.Positivity

/-!
# Two-sided soft thresholding

Each coordinate is soft thresholded using its own nonnegative threshold.
The resulting magnitude is clipped to the prescribed upper bound and the
input sign is restored. An infinite upper bound leaves that coordinate
unclipped. The module also proves box membership and monotonicity of the
clipped magnitudes as the threshold multiplier increases.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

variable {ι : Type*}

/-- For nonnegative lower thresholds `ω` and extended nonnegative upper bounds `α`, two-sided
soft thresholding acts coordinatewise on `PiLp 2 (fun _ : ι ↦ ℝ)`. Each soft-threshold magnitude
is projected to the interval from zero to the finite upper bound, or left unclipped when the
upper bound is infinite, and is then multiplied by the input coordinate's real sign. -/
def twoSidedSoftThreshold (ω : ι → NNReal) (α : ι → ENNReal) :
    PiLp 2 (fun _ : ι ↦ ℝ) → PiLp 2 (fun _ : ι ↦ ℝ) :=
  WithLp.map 2 <|
    Pi.map fun i ↦
      fun t ↦
        (if hα : α i = ⊤ then
           |soft_thresholding (ω i : ℝ) t|
         else
           Set.projIcc 0 (α i).toReal (by positivity) |soft_thresholding (ω i : ℝ) t|) * Real.sign t

@[inherit_doc] scoped[TwoSidedSoftThreshold] notation "𝓢[" ω ", " α "]" =>
  twoSidedSoftThreshold ω α

open scoped TwoSidedSoftThreshold

variable {ι : Type*}

-- Proof sketch: unfold `twoSidedSoftThreshold`; evaluation at coordinate `i` is definitionally
-- the displayed coordinatewise `WithLp.map` formula.
/-- Evaluating `𝓢[ω, α]` at coordinate `i` gives the scalar truncated magnitude times the sign of
the `i`-th coordinate. -/
@[simp] theorem twoSidedSoftThreshold_apply
    (ω : ι → NNReal) (α : ι → ENNReal) (x : PiLp 2 (fun _ : ι ↦ ℝ)) (i : ι) :
    𝓢[ω, α] x i =
      (if α i = ⊤ then
         |soft_thresholding (ω i : ℝ) (x i)|
       else
         Set.projIcc 0 (α i).toReal (by positivity) |soft_thresholding (ω i : ℝ) (x i)|) *
        Real.sign (x i) := by
  -- Unfold the coordinatewise `WithLp.map` definition.
  rfl

-- Proof sketch: when `α i = ∞`, the truncation in the coordinate formula disappears, leaving the
-- scalar soft-threshold magnitude `|soft_thresholding (ω i : ℝ) (x i)|`; multiplying by `Real.sign (x i)`
-- recovers the scalar soft-thresholding value.
/-- With no upper clipping, the two-sided soft-thresholding operator reduces coordinatewise to the
scalar soft-thresholding map. -/
@[simp] theorem twoSidedSoftThreshold_top
    (ω : ι → NNReal) (x : PiLp 2 (fun _ : ι ↦ ℝ)) :
    (fun i ↦ 𝓢[ω, fun _ ↦ (⊤ : ENNReal)] x i) =
      fun i ↦ soft_thresholding (ω i : ℝ) (x i) := by
  funext i
  -- In the `α = ⊤` branch, the coordinate formula becomes the scalar sign/radius display.
  calc
    𝓢[ω, fun _ ↦ (⊤ : ENNReal)] x i = |soft_thresholding (ω i : ℝ) (x i)| * Real.sign (x i) := by
      simp [twoSidedSoftThreshold_apply]
    _ = soft_thresholding (ω i : ℝ) (x i) := by
      rw [Real.abs_soft_thresholding_mul_sign]


-- Proof sketch: extensionality in the coordinate `i`; combine
-- `twoSidedSoftThreshold_top` with the upstream owner evaluation formula
-- `softThreshold_apply`.
/-- With a constant nonnegative threshold and no upper clipping, two-sided soft thresholding
is exactly the coordinatewise soft-thresholding operator. -/
@[simp] theorem twoSidedSoftThreshold_top_const
    (ω : NNReal) :
    𝓢[(fun _ : ι ↦ ω), fun _ ↦ (⊤ : ENNReal)] = softThreshold (ω : ℝ) := by
  funext x
  ext i
  -- Specialize the unbounded coordinate identity to the constant threshold family.
  simpa [softThreshold_apply] using
    congrArg (fun f : ι → ℝ ↦ f i) (twoSidedSoftThreshold_top (ω := fun _ : ι ↦ ω) (x := x))
open scoped TwoSidedSoftThreshold



end


open scoped TwoSidedSoftThreshold
variable {ι : Type*} [Fintype ι]

lemma abs_twoSidedSoftThreshold_apply_eq_clipped_radius
    (ω : ι → NNReal) (α : ι → ENNReal) (x : PiLp 2 (fun _ : ι ↦ ℝ)) (i : ι) :
    |twoSidedSoftThreshold ω α x i| =
      if hα : α i = ⊤ then
        max (|x i| - (ω i : ℝ)) 0
      else
        ((Set.projIcc 0 (α i).toReal (by positivity)
            (max (|x i| - (ω i : ℝ)) 0) : Set.Icc 0 (α i).toReal) : ℝ) := by
  -- Route correction: prove the coordinate magnitude formula first, then use it for both the box
  -- membership bridge and the monotonicity of the source-facing root function.
  by_cases hα : α i = ⊤
  · by_cases hxi : x i = 0
    · simp [twoSidedSoftThreshold_apply, hα, hxi]
    · have hsign : |Real.sign (x i)| = 1 := by
        obtain hneg | hpos := lt_or_gt_of_ne hxi
        · simp [Real.sign_of_neg hneg]
        · simp [Real.sign_of_pos hpos]
      calc
        |twoSidedSoftThreshold ω α x i| = |(|soft_thresholding (ω i : ℝ) (x i)| * Real.sign (x i))| := by
          simp [twoSidedSoftThreshold_apply, hα]
        _ = |soft_thresholding (ω i : ℝ) (x i)| * |Real.sign (x i)| := by
          rw [abs_mul, abs_of_nonneg (abs_nonneg _)]
        _ = max (|x i| - (ω i : ℝ)) 0 * 1 := by
          rw [Real.abs_soft_thresholding (μ := ω i) (t := x i), hsign]
        _ = max (|x i| - (ω i : ℝ)) 0 := by ring
        _ = if hα' : α i = ⊤ then max (|x i| - (ω i : ℝ)) 0 else
              ((Set.projIcc 0 (α i).toReal (by positivity)
                  (max (|x i| - (ω i : ℝ)) 0) : Set.Icc 0 (α i).toReal) : ℝ) := by
              simp [hα]
  · by_cases hxi : x i = 0
    · simp [twoSidedSoftThreshold_apply, hα, hxi]
    · have hsign : |Real.sign (x i)| = 1 := by
        obtain hneg | hpos := lt_or_gt_of_ne hxi
        · simp [Real.sign_of_neg hneg]
        · simp [Real.sign_of_pos hpos]
      calc
        |twoSidedSoftThreshold ω α x i| =
            |(((Set.projIcc 0 (α i).toReal (by positivity) |soft_thresholding (ω i : ℝ) (x i)| :
                Set.Icc 0 (α i).toReal) : ℝ) * Real.sign (x i))| := by
              simp [twoSidedSoftThreshold_apply, hα]
        _ =
            ((Set.projIcc 0 (α i).toReal (by positivity) |soft_thresholding (ω i : ℝ) (x i)| :
                Set.Icc 0 (α i).toReal) : ℝ) * |Real.sign (x i)| := by
              rw [abs_mul, abs_of_nonneg]
              exact (Set.projIcc 0 (α i).toReal (by positivity)
                |soft_thresholding (ω i : ℝ) (x i)|).property.1
        _ =
            ((Set.projIcc 0 (α i).toReal (by positivity)
                (max (|x i| - (ω i : ℝ)) 0) : Set.Icc 0 (α i).toReal) : ℝ) * 1 := by
              rw [Real.abs_soft_thresholding (μ := ω i) (t := x i), hsign]
        _ =
            ((Set.projIcc 0 (α i).toReal (by positivity)
                (max (|x i| - (ω i : ℝ)) 0) : Set.Icc 0 (α i).toReal) : ℝ) := by
              ring
        _ = if hα' : α i = ⊤ then max (|x i| - (ω i : ℝ)) 0 else
              ((Set.projIcc 0 (α i).toReal (by positivity)
                  (max (|x i| - (ω i : ℝ)) 0) : Set.Icc 0 (α i).toReal) : ℝ) := by
              simp [hα]

/-- every two-sided thresholded point lies in the symmetric box
supporting the weighted box penalty. -/
lemma twoSidedSoftThreshold_mem_effective_box
    (ω : ι → NNReal) (α : ι → ENNReal) (x : PiLp 2 (fun _ : ι ↦ ℝ)) :
    ∀ i, ENNReal.ofReal |twoSidedSoftThreshold ω α x i| ≤ α i := by
  intro i
  -- Keep the finite branch in `ℝ` until the clipped radius bound is complete, then transport once
  -- to `ENNReal`.
  rw [abs_twoSidedSoftThreshold_apply_eq_clipped_radius (ω := ω) (α := α) (x := x) (i := i)]
  by_cases hα : α i = ⊤
  · simp [hα]
  · let c : Set.Icc (0 : ℝ) (α i).toReal :=
      Set.projIcc 0 (α i).toReal (by positivity) (max (|x i| - (ω i : ℝ)) 0)
    have hc_le : (c : ℝ) ≤ (α i).toReal := c.property.2
    simpa [hα, c] using ENNReal.ofReal_le_of_le_toReal hc_le

/-- for each coordinate, the magnitude of the clipped thresholded point
is antitone in the multiplier. -/
lemma abs_twoSidedSoftThreshold_apply_antitone
    (ω : ι → NNReal) (α : ι → ENNReal) (x : PiLp 2 (fun _ : ι ↦ ℝ)) (i : ι) :
    Antitone (fun lam : NNReal ↦ |twoSidedSoftThreshold (fun j ↦ lam * ω j) α x i|) := by
  intro lam₁ lam₂ hle
  -- Compare the unclipped radii first, then use the monotonicity of interval projection.
  have hradius :
      max (|x i| - ((lam₂ * ω i : NNReal) : ℝ)) 0 ≤
        max (|x i| - ((lam₁ * ω i : NNReal) : ℝ)) 0 := by
    have hmul :
        (((lam₁ * ω i : NNReal) : ℝ)) ≤ (((lam₂ * ω i : NNReal) : ℝ)) := by
      exact_mod_cast (show lam₁ * ω i ≤ lam₂ * ω i by
        exact mul_le_mul_left hle (ω i))
    have hsub :
        |x i| - ((lam₂ * ω i : NNReal) : ℝ) ≤
          |x i| - ((lam₁ * ω i : NNReal) : ℝ) := by
      linarith
    exact max_le_max_right 0 hsub
  change |𝓢[(fun j ↦ lam₂ * ω j), α] x i| ≤ |𝓢[(fun j ↦ lam₁ * ω j), α] x i|
  rw [abs_twoSidedSoftThreshold_apply_eq_clipped_radius
      (ω := fun j ↦ lam₂ * ω j) (α := α) (x := x) (i := i)]
  rw [abs_twoSidedSoftThreshold_apply_eq_clipped_radius
      (ω := fun j ↦ lam₁ * ω j) (α := α) (x := x) (i := i)]
  by_cases hα : α i = ⊤
  · simpa [hα] using hradius
  · -- In the finite branch, `Set.projIcc` preserves order on the clipped radii.
    simpa [hα] using
      (Set.monotone_projIcc (a := (0 : ℝ)) (b := (α i).toReal) (h := by positivity) hradius)

end
