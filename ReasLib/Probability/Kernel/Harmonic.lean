/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Harmonic functions for kernels

A real-valued function is harmonic for a kernel when it is integrable against each
row and equals its row integral pointwise. The two inequalities define subharmonicity
and superharmonicity.

Harmonicity off a boundary set is closed under real linear combinations. A solution
to the Dirichlet problem is harmonic off the boundary and agrees with the prescribed
data on the boundary.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 17 and 19.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

noncomputable section

namespace ProbabilityTheory

universe u

variable {E : Type u} [MeasurableSpace E]

/-- A real-valued function is subharmonic for a kernel `p` if it is integrable against every
kernel row and its kernel integral `p f` dominates it pointwise. -/
@[expose] def IsSubharmonic (p : Kernel E E) (f : E → ℝ) : Prop :=
  (∀ x : E, Integrable f (p x)) ∧ ∀ x : E, f x ≤ ∫ y, f y ∂p x

/-- A function is subharmonic exactly when it is integrable against each kernel row and satisfies
`f x ≤ ∫ y, f y ∂p x` for all `x`. -/
theorem isSubharmonic_iff (p : Kernel E E) (f : E → ℝ) :
    IsSubharmonic p f ↔
      (∀ x : E, Integrable f (p x)) ∧ ∀ x : E, f x ≤ ∫ y, f y ∂p x := by
  rfl

/-- A real-valued function is superharmonic for a kernel `p` if it is integrable against every
kernel row and dominates its kernel integral `p f` pointwise. -/
@[expose] def IsSuperharmonic (p : Kernel E E) (f : E → ℝ) : Prop :=
  (∀ x : E, Integrable f (p x)) ∧ ∀ x : E, ∫ y, f y ∂p x ≤ f x

/-- A function is superharmonic exactly when it is integrable against each kernel row and satisfies
`∫ y, f y ∂p x ≤ f x` for all `x`. -/
theorem isSuperharmonic_iff (p : Kernel E E) (f : E → ℝ) :
    IsSuperharmonic p f ↔
      (∀ x : E, Integrable f (p x)) ∧ ∀ x : E, ∫ y, f y ∂p x ≤ f x := by
  rfl

/-- A real-valued function is harmonic for a kernel `p` if it is integrable against every
kernel row and agrees pointwise with its kernel integral `p f`. -/
@[expose] def IsHarmonic (p : Kernel E E) (f : E → ℝ) : Prop :=
  (∀ x : E, Integrable f (p x)) ∧ ∀ x : E, f x = ∫ y, f y ∂p x

/-- A function is harmonic exactly when it is integrable against each kernel row and satisfies
`f x = ∫ y, f y ∂p x` for all `x`. -/
theorem isHarmonic_iff (p : Kernel E E) (f : E → ℝ) :
    IsHarmonic p f ↔
      (∀ x : E, Integrable f (p x)) ∧ ∀ x : E, f x = ∫ y, f y ∂p x := by
  rfl

/-- A real-valued function is harmonic outside a set `A` for a kernel `p` if at every state
`x ∉ A` it is integrable against the full kernel row `p x` and equals its row integral at `x`. -/
@[expose] def IsHarmonicOutside (p : Kernel E E) (A : Set E) (f : E → ℝ) : Prop :=
  ∀ ⦃x : E⦄, x ∉ A → Integrable f (p x) ∧ f x = ∫ y, f y ∂p x

/-- Harmonicity outside `A` is equivalent to integrability against `p x` and the fixed-point
identity for the kernel integral at each state `x ∉ A`. -/
theorem isHarmonicOutside_iff (p : Kernel E E) (A : Set E) (f : E → ℝ) :
    IsHarmonicOutside p A f ↔
      (∀ ⦃x : E⦄, x ∉ A → Integrable f (p x) ∧ f x = ∫ y, f y ∂p x) := by
  rfl

/-- If `f` and `g` are harmonic outside the same set `A` for a kernel `κ`, then every real
linear combination `α • f + β • g` is harmonic outside `A` for `κ`. -/
theorem IsHarmonicOutside.smul_add
    {κ : Kernel E E} {A : Set E} {f g : E → ℝ}
    (hf : IsHarmonicOutside κ A f) (hg : IsHarmonicOutside κ A g) (α β : ℝ) :
    IsHarmonicOutside κ A (α • f + β • g) := by
  -- For each `x ∉ A`, combine row-wise integrability and use linearity of the integral
  -- with the harmonicity identities for `f` and `g`.
  intro x hx
  rcases hf hx with ⟨hf_int, hf_eq⟩
  rcases hg hx with ⟨hg_int, hg_eq⟩
  -- Combine the two row-wise integrability statements using linearity of `Integrable`.
  have h_integrable : Integrable (α • f + β • g) (κ x) :=
    (hf_int.smul α).add (hg_int.smul β)
  -- Move the harmonicity identities through scalar multiplication before adding them.
  have hf_smul :
      α • f x = ∫ y, (α • f) y ∂κ x := by
    calc
      α • f x = α • (∫ y, f y ∂κ x) := by rw [hf_eq]
      _ = ∫ y, (α • f) y ∂κ x := by
        simpa [Pi.smul_apply] using
          (integral_smul α (fun y : E ↦ f y) (μ := κ x)).symm
  have hg_smul :
      β • g x = ∫ y, (β • g) y ∂κ x := by
    calc
      β • g x = β • (∫ y, g y ∂κ x) := by rw [hg_eq]
      _ = ∫ y, (β • g) y ∂κ x := by
        simpa [Pi.smul_apply] using
          (integral_smul β (fun y : E ↦ g y) (μ := κ x)).symm
  refine ⟨h_integrable, ?_⟩
  -- Rewrite the pointwise value using the harmonicity identities for `f` and `g`.
  calc
    (α • f + β • g) x = α • f x + β • g x := by
      simp
    _ = ∫ y, (α • f) y ∂κ x + ∫ y, (β • g) y ∂κ x := by
      rw [hf_smul, hg_smul]
    _ = ∫ y, (α • f + β • g) y ∂κ x := by
      simpa [Pi.add_apply] using
        (integral_add' (hf_int.smul α) (hg_int.smul β)).symm

/-- A globally harmonic function for a kernel is harmonic outside every subset of its state space. -/
theorem IsHarmonic.isHarmonicOutside {p : Kernel E E} {f : E → ℝ}
    (h : IsHarmonic p f) (A : Set E) :
    IsHarmonicOutside p A f := by
  intro x hx
  exact ⟨h.1 x, h.2 x⟩

/-- A function `f` solves the Dirichlet problem on `E \ A` for `p - I` with boundary datum `g`
on `A` if `f` is harmonic outside `A` for the kernel `p` and agrees with `g` on `A`. -/
@[expose] def SolvesDirichletProblem (p : Kernel E E) (A : Set E) (g f : E → ℝ) : Prop :=
  IsHarmonicOutside p A f ∧ Set.EqOn f g A

/-- Solving the Dirichlet problem means being harmonic off the boundary set and matching the
boundary datum on that boundary. -/
theorem solvesDirichletProblem_iff (p : Kernel E E) (A : Set E) (g f : E → ℝ) :
    SolvesDirichletProblem p A g f ↔ IsHarmonicOutside p A f ∧ Set.EqOn f g A :=
  Iff.rfl

end ProbabilityTheory
