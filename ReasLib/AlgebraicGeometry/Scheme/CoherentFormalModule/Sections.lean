/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.CategoryTheory.InverseSystem.Sequential

/-!
# Global sections of coherent formal modules

Let `I ≤ a` be ideals of a Noetherian ring `A` and let `U` be the complement of
`V(a)` in `Spec A`. For a coherent formal module on `U` with respect to the
restriction of `I`, `sectionsSystem` takes global sections at each stage, with
scalars in `A` via the inclusion of `U`. The module `sectionsLimit` is the inverse
limit of this tower in the category of `A`-modules.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The inverse system of `A`-modules obtained by taking global sections of a coherent
formal module on the open subscheme in an affine algebraization setup. -/
abbrev sectionsSystem (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) :
    SequentialInverseSystem (ModuleCat A) :=
  F.obj ⋙ (SheafOfModules.isCoherent (S.U.toScheme).ringCatSheaf).ι ⋙
    Scheme.Hom.globalSectionsFunctor S.U.ι

/-- The module of global sections obtained as the categorical inverse limit of a
coherent formal-module system on an affine algebraization open subscheme. -/
noncomputable def sectionsLimit (S : AffineAlgebraizationSetup A)
    (F : CoherentFormalModules S.U.toScheme
      ((Scheme.idealSheafDataOfIdealOnSpec S.I).comap S.U.ι)) : ModuleCat A :=
  limit (sectionsSystem S F)

end AlgebraicGeometry.Scheme.CoherentFormalModules
