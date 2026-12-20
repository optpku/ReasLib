/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import ReasLib.Algebra.Category.ModuleCat.Localization.Torsion

/-!
# Serre quotient of modules by S-torsion

The exact localization functor `ModuleCat R ⥤ ModuleCat (Localization S)` descends uniquely
through the Serre quotient by `S`-torsion. Restriction of scalars, followed by the Serre
quotient functor, is the canonical inverse on objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe v u

namespace ModuleCat

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- Localization of modules, bundled as an exact functor. -/
def localizedExactFunctor (S : Submonoid R) :
    ModuleCat.{v} R ⥤ₑ ModuleCat.{v} (Localization S) :=
  ExactFunctor.of (localizedModuleFunctor.{v} S)

/-- The exact functor induced on the Serre quotient of `S`-torsion modules by localization. -/
def inducedLocalizedFunctor (S : Submonoid R) :
    (isTorsion' S).isoModSerre.Localization ⥤ ModuleCat.{v} (Localization S) :=
  SerreClassLocalization.liftOfLeKernel (isTorsion' S).isoModSerre.Q
    (isTorsion' S) (localizedModuleFunctor.{v} S) le_rfl

/-- Restriction of scalars, then the Serre quotient by `S`-torsion. -/
def quotientRestrictScalars (S : Submonoid R) :
    ModuleCat.{v} (Localization S) ⥤ (isTorsion' S).isoModSerre.Localization :=
  restrictScalars (algebraMap R (Localization S)) ⋙ (isTorsion' S).isoModSerre.Q

/-- The Serre quotient followed by the induced functor recovers localization of modules. -/
def inducedLocalizedFunctor_fac (S : Submonoid R) :
    (isTorsion' S).isoModSerre.Q ⋙ inducedLocalizedFunctor S ≅
      localizedModuleFunctor.{v} S :=
  SerreClassLocalization.liftOfLeKernelFac (isTorsion' S).isoModSerre.Q
    (isTorsion' S) (localizedModuleFunctor.{v} S) le_rfl

end ModuleCat
