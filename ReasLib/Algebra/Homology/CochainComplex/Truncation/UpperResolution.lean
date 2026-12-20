/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Horseshoe
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Transition

/-!
# Upper-Truncation Resolution Towers

This file owns direct systems of bounded-above, termwise-`P` resolutions of
the canonical upper truncations of a cochain complex.  Its naming and public
surface are dual to `CochainComplex.LowerTruncation.Resolution`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

universe v u

namespace CochainComplex.UpperTruncation

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- 06XX (Lemma 13.29.1): the cutoff of the `n`th upper-truncation stage. -/
@[stacks 06XX]
abbrev index (n : ℕ) : ℤ := (n : ℤ) + 1

/-- A canonical upper-truncation stage whose cutoff contains the cochain
degree `i`. -/
abbrev stageForDegree (i : ℤ) : ℕ := Int.toNat i

/-- 06XX (Lemma 13.29.1): the `n`th canonical upper truncation of `K`. -/
@[stacks 06XX]
abbrev stage (K : CochainComplex A ℤ) (n : ℕ) : CochainComplex A ℤ :=
  K.truncLE (index n)

namespace Resolution

variable {P : ObjectProperty A} {K : CochainComplex A ℤ}

end Resolution

end CochainComplex.UpperTruncation
