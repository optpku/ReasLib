/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Horseshoes for Property-Indexed Bounded-Below Resolutions

This file owns the property-neutral data of a horseshoe for variable-lower-bound right
resolutions.  A horseshoe retains a prescribed resolution of the left term, chooses a resolution
of the right term, and records a short exact resolving row together with its comparison from the
source row.  Existence requires additional hypotheses on the object property and belongs in
specialized modules.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.Plus.TermsIn.QuasiIsoTo

variable {A : Type u} [Category.{v} A] [Abelian A]
  {P : ObjectProperty A}

/-- A property-indexed bounded-below horseshoe extending a prescribed right resolution of the
left term of a short complex.  Both the source row and the underlying resolving row are short
exact. -/
@[stacks 013T "property-indexed bounded-below horseshoe"]
structure Horseshoe (S : ShortComplex (CochainComplex A ℤ))
    (R : QuasiIsoTo P S.X₁) where
  /-- The source row is short exact. -/
  sourceShortExact : S.ShortExact
  /-- The chosen property-indexed bounded-below resolution of the right term. -/
  rightResolution : QuasiIsoTo P S.X₃
  /-- The middle bounded-below complex whose terms satisfy `P`. -/
  middle : Plus.TermsIn P
  /-- The left arrow of the resolving row. -/
  f : R.model ⟶ middle
  /-- The right arrow of the resolving row. -/
  g : middle ⟶ rightResolution.model
  /-- The two arrows of the resolving row have zero composite. -/
  zero : f ≫ g = 0
  /-- The comparison from the source row to the underlying resolving row. -/
  comparison : S ⟶
    (ShortComplex.mk f g zero).map (Plus.TermsIn.ι P)
  /-- The left component is the comparison of the prescribed resolution. -/
  comparison_left : comparison.τ₁ = R.comparison
  /-- The right component is the comparison of the chosen right resolution. -/
  comparison_right : comparison.τ₃ = rightResolution.comparison
  /-- The underlying resolving row is short exact. -/
  shortExact :
    ((ShortComplex.mk f g zero).map (Plus.TermsIn.ι P)).ShortExact

attribute [simp] Horseshoe.comparison_left Horseshoe.comparison_right

namespace Horseshoe

variable {S : ShortComplex (CochainComplex A ℤ)}
  {R : QuasiIsoTo P S.X₁}

/-- The resolving row of bounded-below termwise-`P` complexes in a horseshoe. -/
abbrev row (H : Horseshoe S R) : ShortComplex (Plus.TermsIn P) :=
  ShortComplex.mk H.f H.g H.zero

/-- The degree-`n` short complex underlying the resolving row. -/
abbrev rowEval (H : Horseshoe S R) (n : ℤ) : ShortComplex A :=
  (H.row.map (Plus.TermsIn.ι P)).map
    (HomologicalComplex.eval A (ComplexShape.up ℤ) n)

/-- The comparison from the source row to the resolving row, expressed through `row`. -/
abbrev rowComparison (H : Horseshoe S R) : S ⟶ H.row.map (Plus.TermsIn.ι P) :=
  H.comparison

/-- The middle component of the comparison carried by a property-indexed horseshoe. -/
abbrev middleComparison (H : Horseshoe S R) : S.X₂ ⟶ H.middle :=
  H.comparison.τ₂

end Horseshoe

end CochainComplex.Plus.TermsIn.QuasiIsoTo
