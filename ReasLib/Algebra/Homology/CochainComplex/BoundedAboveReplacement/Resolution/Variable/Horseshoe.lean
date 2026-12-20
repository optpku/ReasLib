/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Horseshoes for Property-Indexed Bounded-Above Resolutions

This file owns the property-neutral data of a horseshoe for variable-upper-bound left
resolutions.  A horseshoe chooses a resolution of the left term, retains a prescribed resolution
of the right term, and records a short exact resolving row together with its comparison to the
source row.  Existence requires additional hypotheses on the object property and belongs in
specialized modules.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.Minus.TermsIn.QuasiIsoFrom

variable {A : Type u} [Category.{v} A] [Abelian A]
  {P : ObjectProperty A}

/-- A property-indexed bounded-above horseshoe extending a prescribed left resolution of the
right term of a short complex.  Both the source row and the underlying resolving row are short
exact. -/
@[stacks 064C "property-indexed bounded-above horseshoe"]
structure Horseshoe (S : ShortComplex (CochainComplex A ℤ))
    (R : QuasiIsoFrom P S.X₃) where
  /-- The source row is short exact. -/
  sourceShortExact : S.ShortExact
  /-- The chosen property-indexed bounded-above resolution of the left term. -/
  leftResolution : QuasiIsoFrom P S.X₁
  /-- The middle bounded-above complex whose terms satisfy `P`. -/
  middle : Minus.TermsIn P
  /-- The left arrow of the resolving row. -/
  f : leftResolution.model ⟶ middle
  /-- The right arrow of the resolving row. -/
  g : middle ⟶ R.model
  /-- The two arrows of the resolving row have zero composite. -/
  zero : f ≫ g = 0
  /-- The comparison from the underlying resolving row to the source row. -/
  comparison :
    (ShortComplex.mk f g zero).map (Minus.TermsIn.ι P) ⟶ S
  /-- The left component is the comparison of the chosen left resolution. -/
  comparison_left : comparison.τ₁ = leftResolution.comparison
  /-- The right component is the comparison of the prescribed resolution. -/
  comparison_right : comparison.τ₃ = R.comparison
  /-- The underlying resolving row is short exact. -/
  shortExact :
    ((ShortComplex.mk f g zero).map (Minus.TermsIn.ι P)).ShortExact

attribute [simp] Horseshoe.comparison_left Horseshoe.comparison_right

namespace Horseshoe

variable {S : ShortComplex (CochainComplex A ℤ)}
  {R : QuasiIsoFrom P S.X₃}

/-- The resolving row of bounded-above termwise-`P` complexes in a horseshoe. -/
abbrev row (H : Horseshoe S R) : ShortComplex (Minus.TermsIn P) :=
  ShortComplex.mk H.f H.g H.zero

/-- The degree-`n` short complex underlying the resolving row. -/
abbrev rowEval (H : Horseshoe S R) (n : ℤ) : ShortComplex A :=
  (H.row.map (Minus.TermsIn.ι P)).map
    (HomologicalComplex.eval A (ComplexShape.up ℤ) n)

/-- The comparison from the resolving row to the source row, expressed through `row`. -/
abbrev rowComparison (H : Horseshoe S R) : H.row.map (Minus.TermsIn.ι P) ⟶ S :=
  H.comparison

/-- The middle component of the comparison carried by a property-indexed horseshoe. -/
abbrev middleComparison (H : Horseshoe S R) :
    (H.middle : CochainComplex A ℤ) ⟶ S.X₂ :=
  H.comparison.τ₂

end Horseshoe

end CochainComplex.Minus.TermsIn.QuasiIsoFrom
