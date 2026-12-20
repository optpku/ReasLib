/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat

/-!
# The derived Berthelot-Ogus eta functor

Termwise `f`-torsion-free complexes form a localization model for the derived category when `f`
is a nonzerodivisor.  The eta model inverts the restricted quasi-isomorphisms, so the standard
localization lift constructs `Lη_f` together with one natural comparison isomorphism controlling
its action on both objects and morphisms.
@stack 0F7R
-/

@[expose] public section

open CategoryTheory ComplexShape
open scoped nonZeroDivisors

noncomputable section

universe u

namespace CochainComplex.BerthelotOgus.Int.Derived

variable {A : Type u} [CommRing A]
variable (f : nonZeroDivisors A)

/-- The inclusion of the canonical eta domain into all integer-indexed cochain complexes. -/
@[stacks 0F7R "canonical eta-domain inclusion"]
abbrev domainInclusion :
    Int.Domain.{u, u} (f : A) ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  ObjectProperty.ι
    (HomologicalComplex.IsTermwiseSMulRegular (r := (f : A)) :
      ObjectProperty (CochainComplex (ModuleCat.{u} A) ℤ))

/-- Quasi-isomorphisms in the canonical eta domain. -/
@[stacks 0F7R "quasi-isomorphisms in the eta domain"]
abbrev quasiIso : MorphismProperty (Int.Domain.{u, u} (f : A)) :=
  (HomologicalComplex.quasiIso (ModuleCat.{u} A) (up ℤ)).inverseImage (domainInclusion f)

/-- The canonical realization of the eta domain in the derived category. -/
@[stacks 0F7R "derived realization of the eta domain"]
abbrev toDerived :
    Int.Domain.{u, u} (f : A) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  domainInclusion f ⋙ DerivedCategory.Q

end CochainComplex.BerthelotOgus.Int.Derived
