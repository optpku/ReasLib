/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Finite maxima of real-valued functions

The function `maxTypeObjective` takes the pointwise maximum of a nonempty finite
family. Its value is at most a given threshold exactly when every component value
is at most that threshold. If every component is convex on a common set, their
pointwise maximum is convex on that set.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 2.
-/

public section

noncomputable section

universe u

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The pointwise maximum of a nonempty finite family of real-valued functions. -/
@[expose] def maxTypeObjective {X : Type*} (fi : ι → X → ℝ) : X → ℝ :=
  fun x ↦ Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ fi i x

/-- Evaluating the max-type objective at `x` returns the finite maximum of the component values. -/
theorem maxTypeObjective_apply {X : Type*} (fi : ι → X → ℝ) (x : X) :
    maxTypeObjective fi x =
      Finset.univ.sup' Finset.univ_nonempty (fun i : ι ↦ fi i x) :=
  rfl

/-- The finite maximum is bounded above by `t` at `x` exactly when every component is. -/
theorem maxTypeObjective_le_iff {X : Type*} (fi : ι → X → ℝ) (x : X) (t : ℝ) :
    maxTypeObjective fi x ≤ t ↔ ∀ i : ι, fi i x ≤ t := by
  rw [maxTypeObjective_apply, Finset.sup'_le_iff]
  simp

variable {E : Type u} [AddCommMonoid E] [Module ℝ E]

/-- If every component of a nonempty finite family is convex on `s`, its pointwise maximum
is convex on `s`. -/
theorem maxTypeObjective_convexOn
    (s : Set E) (fi : ι → E → ℝ) (hfi : ∀ i : ι, ConvexOn ℝ s (fi i)) :
    ConvexOn ℝ s (maxTypeObjective fi) := by
  have hdef : maxTypeObjective fi = Finset.univ.sup' Finset.univ_nonempty fi := by
    funext x
    rw [maxTypeObjective_apply, Finset.sup'_apply]
  rw [hdef]
  exact
    Finset.sup'_induction Finset.univ_nonempty fi
      (fun _ hg₁ _ hg₂ ↦ hg₁.sup hg₂)
      (fun i _ ↦ hfi i)
