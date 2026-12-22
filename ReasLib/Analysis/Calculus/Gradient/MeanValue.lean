/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen, Zichen Wang, ReasBook Team
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The gradient mean value theorem along a segment -/
public section
noncomputable section
open Set InnerProductSpace

/-- The derivative of an affine real function is its linear coefficient. -/
lemma Real.hasDerivAt_affine (a b c : ℝ) : HasDerivAt (fun x ↦ a * x + b) a c := by
  have h_linear : HasDerivAt (fun x ↦ a * x) a c := by
    simpa [mul_one] using (_root_.hasDerivAt_id c).const_mul a
  simpa using h_linear.add_const b

/-- Differentiation of an affine line identifies the derivative with the gradient inner product. -/
theorem Differentiable.hasDerivAt_line_inner_gradient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f : F → ℝ} (hf : Differentiable ℝ f)
    (x v : F) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (inner ℝ (gradient f (x + t • v)) v) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const v |>.const_add x
  rw [inner_gradient_left]
  exact (hf (x + t • v)).hasFDerivAt.comp_hasDerivAt t hline

/-- The mean value formula needs gradients only on the parameterized closed segment.
It also applies to a zero direction; no continuity of the gradient is required. -/
theorem exists_hasGradientAt_eq_sub_on_segment
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {f' : E → E} (x p : E)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasGradientAt f (f' (x + t • p)) (x + t • p)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, inner ℝ (f' (x + t • p)) p = f (x + p) - f x := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • p)
  let g' : ℝ → ℝ := fun t ↦ inner ℝ (f' (x + t • p)) p
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    simpa [g, g', Function.comp_def] using (hf t ht).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const p).const_add x)
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (HasDerivAt.continuousOn hderiv) (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩)
  refine ⟨t, ht, ?_⟩
  simpa [g, g'] using heq
