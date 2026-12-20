/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Additive rules for gradients

Gradients of sums, differences, finite sums and affine translations, derived from the
corresponding Fréchet derivative rules and the Riesz representation.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace
open scoped Topology Gradient BigOperators

variable {𝕜 F : Type*} [RCLike 𝕜]
variable [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
variable {f g : F → 𝕜} {f' g' x : F} {s : Set F} {L : Filter F}

/-- Gradients add along a filter. -/
theorem HasGradientAtFilter.add (hf : HasGradientAtFilter f f' x L)
    (hg : HasGradientAtFilter g g' x L) :
    HasGradientAtFilter (fun y ↦ f y + g y) (f' + g') x L := by
  unfold HasGradientAtFilter at *
  simpa only [map_add] using! hf.add hg

/-- Gradients within a set add. -/
theorem HasGradientWithinAt.add (hf : HasGradientWithinAt f f' s x)
    (hg : HasGradientWithinAt g g' s x) :
    HasGradientWithinAt (fun y ↦ f y + g y) (f' + g') s x :=
  HasGradientAtFilter.add hf hg

/-- Gradients at a point add. -/
theorem HasGradientAt.add (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x :=
  HasGradientAtFilter.add hf hg

/-- The gradient of a sum is the sum of the gradients at differentiability points. -/
theorem gradient_add (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (fun y ↦ f y + g y) x = ∇ f x + ∇ g x :=
  (hf.hasGradientAt.add hg.hasGradientAt).gradient

/-- Adding a constant preserves a gradient along a filter. -/
theorem HasGradientAtFilter.add_const (hf : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun y ↦ f y + c) f' x L :=
  add_zero f' ▸ hf.add (hasGradientAtFilter_const _ _ _)

/-- Adding a constant preserves a gradient within a set. -/
theorem HasGradientWithinAt.add_const (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y ↦ f y + c) f' s x :=
  HasGradientAtFilter.add_const hf c

/-- Adding a constant preserves a gradient at a point. -/
theorem HasGradientAt.add_const (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun y ↦ f y + c) f' x :=
  HasGradientAtFilter.add_const hf c

/-- Adding a constant does not change the gradient, including at nondifferentiability points. -/
theorem gradient_add_const (c : 𝕜) : ∇ (fun y ↦ f y + c) x = ∇ f x := by
  unfold gradient
  rw [fderiv_add_const]

/-- Adding a constant on the left preserves a gradient along a filter. -/
theorem HasGradientAtFilter.const_add (hf : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun y ↦ c + f y) f' x L :=
  zero_add f' ▸ (hasGradientAtFilter_const _ _ _).add hf

/-- Adding a constant on the left preserves a gradient within a set. -/
theorem HasGradientWithinAt.const_add (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y ↦ c + f y) f' s x :=
  HasGradientAtFilter.const_add hf c

/-- Adding a constant on the left preserves a gradient at a point. -/
theorem HasGradientAt.const_add (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun y ↦ c + f y) f' x :=
  HasGradientAtFilter.const_add hf c

/-- Adding a constant on the left does not change the gradient. -/
theorem gradient_const_add (c : 𝕜) : ∇ (fun y ↦ c + f y) x = ∇ f x := by
  simpa only [add_comm c] using (gradient_add_const (f := f) (x := x) c)

variable {ι : Type*} {u : Finset ι} {A : ι → F → 𝕜} {A' : ι → F}

/-- The gradient of a finite sum along a filter is the sum of the supplied gradients. -/
theorem HasGradientAtFilter.sum (h : ∀ i ∈ u, HasGradientAtFilter (A i) (A' i) x L) :
    HasGradientAtFilter (fun y ↦ ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x L := by
  unfold HasGradientAtFilter at *
  simpa only [map_sum] using (HasFDerivAtFilter.fun_sum h)

/-- Gradients of a finite family within a set sum to a gradient of its sum. -/
theorem HasGradientWithinAt.sum (h : ∀ i ∈ u, HasGradientWithinAt (A i) (A' i) s x) :
    HasGradientWithinAt (fun y ↦ ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) s x :=
  HasGradientAtFilter.sum h

/-- Gradients of a finite family at a point sum to a gradient of its sum. -/
theorem HasGradientAt.sum (h : ∀ i ∈ u, HasGradientAt (A i) (A' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ u, A i y) (∑ i ∈ u, A' i) x :=
  HasGradientAtFilter.sum h

/-- The gradient of a finite sum is the sum of gradients at differentiability points. -/
theorem gradient_sum (h : ∀ i ∈ u, DifferentiableAt 𝕜 (A i) x) :
    ∇ (fun y ↦ ∑ i ∈ u, A i y) x = ∑ i ∈ u, ∇ (A i) x :=
  (HasGradientAt.sum fun i hi ↦ (h i hi).hasGradientAt).gradient

/-- Negating a function negates its gradient along a filter. -/
theorem HasGradientAtFilter.neg (h : HasGradientAtFilter f f' x L) :
    HasGradientAtFilter (fun y ↦ -f y) (-f') x L := by
  unfold HasGradientAtFilter at *
  simpa only [map_neg] using! h.neg

/-- Negating a function negates its gradient within a set. -/
theorem HasGradientWithinAt.neg (h : HasGradientWithinAt f f' s x) :
    HasGradientWithinAt (fun y ↦ -f y) (-f') s x :=
  HasGradientAtFilter.neg h

/-- Negating a function negates its gradient at a point. -/
theorem HasGradientAt.neg (h : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ -f y) (-f') x :=
  HasGradientAtFilter.neg h

/-- Negation commutes with the gradient, including at nondifferentiability points. -/
theorem gradient_neg : ∇ (fun y ↦ -f y) x = -∇ f x := by
  simp only [gradient, fderiv_fun_neg, map_neg]

/-- Gradients subtract along a filter. -/
theorem HasGradientAtFilter.sub (hf : HasGradientAtFilter f f' x L)
    (hg : HasGradientAtFilter g g' x L) :
    HasGradientAtFilter (fun y ↦ f y - g y) (f' - g') x L := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Gradients subtract within a set. -/
theorem HasGradientWithinAt.sub (hf : HasGradientWithinAt f f' s x)
    (hg : HasGradientWithinAt g g' s x) :
    HasGradientWithinAt (fun y ↦ f y - g y) (f' - g') s x :=
  HasGradientAtFilter.sub hf hg

/-- Gradients subtract at a point. -/
theorem HasGradientAt.sub (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x :=
  HasGradientAtFilter.sub hf hg

/-- The gradient of a difference is the difference of gradients at differentiability points. -/
theorem gradient_sub (hf : DifferentiableAt 𝕜 f x) (hg : DifferentiableAt 𝕜 g x) :
    ∇ (fun y ↦ f y - g y) x = ∇ f x - ∇ g x :=
  (hf.hasGradientAt.sub hg.hasGradientAt).gradient

/-- Subtracting a constant preserves a gradient along a filter. -/
theorem HasGradientAtFilter.sub_const (hf : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun y ↦ f y - c) f' x L := by
  simpa only [sub_eq_add_neg] using hf.add_const (-c)

/-- Subtracting a constant preserves a gradient within a set. -/
theorem HasGradientWithinAt.sub_const (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y ↦ f y - c) f' s x :=
  HasGradientAtFilter.sub_const hf c

/-- Subtracting a constant preserves a gradient at a point. -/
theorem HasGradientAt.sub_const (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun y ↦ f y - c) f' x :=
  HasGradientAtFilter.sub_const hf c

/-- Subtracting a constant does not change the gradient. -/
theorem gradient_sub_const (c : 𝕜) : ∇ (fun y ↦ f y - c) x = ∇ f x := by
  simpa only [sub_eq_add_neg] using (gradient_add_const (f := f) (x := x) (-c))

/-- Subtracting a function from a constant negates its gradient along a filter. -/
theorem HasGradientAtFilter.const_sub (hf : HasGradientAtFilter f f' x L) (c : 𝕜) :
    HasGradientAtFilter (fun y ↦ c - f y) (-f') x L := by
  simpa only [sub_eq_add_neg] using hf.neg.const_add c

/-- Subtracting a function from a constant negates its gradient within a set. -/
theorem HasGradientWithinAt.const_sub (hf : HasGradientWithinAt f f' s x) (c : 𝕜) :
    HasGradientWithinAt (fun y ↦ c - f y) (-f') s x :=
  HasGradientAtFilter.const_sub hf c

/-- Subtracting a function from a constant negates its gradient at a point. -/
theorem HasGradientAt.const_sub (hf : HasGradientAt f f' x) (c : 𝕜) :
    HasGradientAt (fun y ↦ c - f y) (-f') x :=
  HasGradientAtFilter.const_sub hf c

/-- The gradient of a constant minus a function is the negative gradient. -/
theorem gradient_const_sub (c : 𝕜) : ∇ (fun y ↦ c - f y) x = -∇ f x := by
  simpa only [sub_eq_add_neg, gradient_neg] using
    (gradient_const_add (f := fun y ↦ -f y) (x := x) c)
