/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Projective
public import ReasLib.Algebra.Homology.ShortComplex.ChangeOfRings

/-!
# First Tor under successive scalar extension

@stack 00MM
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

namespace ModuleCat.ExtendScalars.TorOne

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- The coefficient-first degree-one derived scalar-extension owner for `Tor₁`. -/
noncomputable abbrev obj (f : R →+* S) (M : ModuleCat R) : ModuleCat S :=
  ((ModuleCat.extendScalars f).leftDerived 1).obj M

/-- The source of the degree-one comparison after a second scalar extension. -/
noncomputable abbrev baseChangeSource
    (f : R →+* S) (g : S →+* T) (M : ModuleCat R) : ModuleCat T :=
  (ModuleCat.extendScalars g).obj (obj f M)

/-- The target degree-one owner for the composite scalar extension. -/
noncomputable abbrev baseChangeTarget
    (f : R →+* S) (g : S →+* T) (M : ModuleCat R) : ModuleCat T :=
  obj (g.comp f) M

/-- The `2 → 1 → 0` scalar-extended projective-resolution window computing `Tor₁`. -/
noncomputable def window (f : R →+* S) (M : ModuleCat R) :
    ShortComplex (ModuleCat S) :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat S) (ComplexShape.down ℕ) 2 1 0).obj
    (((ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.down ℕ)).obj
      (CategoryTheory.projectiveResolution M).complex)

/-- Applying the second scalar extension to the first window identifies it with the window for
the composite ring map. -/
noncomputable def baseChangeWindowIso
    (f : R →+* S) (g : S →+* T) (M : ModuleCat R) :
    ((ModuleCat.extendScalars g).mapShortComplex.obj (window f M)) ≅
      window (g.comp f) M :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat T) (ComplexShape.down ℕ) 2 1 0).mapIso
    ((NatIso.mapHomologicalComplex (ModuleCat.extendScalarsComp f g).symm
      (ComplexShape.down ℕ)).app (CategoryTheory.projectiveResolution M).complex)

end ModuleCat.ExtendScalars.TorOne

#check @ModuleCat.ExtendScalars.TorOne.obj

