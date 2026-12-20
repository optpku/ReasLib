/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Map
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Horseshoe

/-!
# Horseshoes for projective resolutions of cochain complexes

This file specializes the property-indexed bounded-above horseshoe API to projective objects.  The
reusable data and map constructions are owned by `Minus.TermsIn.QuasiIsoFrom.Horseshoe`; this leaf
retains the established projective-resolution names and the projective existence theorems.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.ProjectiveResolution

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A projective horseshoe is the projective specialization of the property-indexed bounded-above
horseshoe extending a prescribed resolution of the right term. -/
@[stacks 064C]
abbrev Horseshoe (S : ShortComplex (CochainComplex A ℤ))
    (P : ProjectiveResolution S.X₃) :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe S P

namespace Horseshoe

variable {S : ShortComplex (CochainComplex A ℤ)}
  {P : ProjectiveResolution S.X₃}

/-- Construct a projective horseshoe from the fields of the neutral property-indexed owner. -/
def mk (sourceShortExact : S.ShortExact)
    (leftResolution : ProjectiveResolution S.X₁) (middle : ProjectiveMinus A)
    (f : leftResolution.model ⟶ middle) (g : middle ⟶ P.model)
    (zero : f ≫ g = 0)
    (comparison : (ShortComplex.mk f g zero).map (ProjectiveMinus.ι A) ⟶ S)
    (comparison_left : comparison.τ₁ = leftResolution.π)
    (comparison_right : comparison.τ₃ = P.π)
    (shortExact : ((ShortComplex.mk f g zero).map (ProjectiveMinus.ι A)).ShortExact) :
    Horseshoe S P :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.mk sourceShortExact leftResolution middle f g zero
    comparison comparison_left comparison_right shortExact

/-- The chosen projective resolution of the left term. -/
abbrev leftResolution (H : Horseshoe S P) : ProjectiveResolution S.X₁ :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.leftResolution H

/-- The middle bounded-above complex of projective objects. -/
abbrev middle (H : Horseshoe S P) : ProjectiveMinus A :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.middle H

/-- The left arrow of the projective resolving row. -/
abbrev f (H : Horseshoe S P) : H.leftResolution.model ⟶ H.middle :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.f H

/-- The right arrow of the projective resolving row. -/
abbrev g (H : Horseshoe S P) : H.middle ⟶ P.model :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.g H

/-- The comparison from the projective resolving row to the source row. -/
abbrev comparison (H : Horseshoe S P) :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.comparison H

/-- The short exact upper resolving row of bounded-above termwise-projective complexes. -/
abbrev row (H : Horseshoe S P) : ShortComplex (ProjectiveMinus A) :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.row H

/-- The comparison from the upper resolving row to the source row, expressed through `row`. -/
abbrev rowComparison (H : Horseshoe S P) : H.row.map (ProjectiveMinus.ι A) ⟶ S :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.rowComparison H

/-- The middle component of the projective horseshoe comparison. -/
abbrev middleComparison (H : Horseshoe S P) :
    (H.middle : CochainComplex A ℤ) ⟶ S.X₂ :=
  Minus.TermsIn.QuasiIsoFrom.Horseshoe.middleComparison H

end Horseshoe

end CochainComplex.ProjectiveResolution
