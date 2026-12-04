/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeZero
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExteriorPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationMonoidal

/-!
# Relative de Rham forms over an affine base

For a scheme over `Spec A`, `oneForms` is the sheaf of relative differentials,
constructed from the universal relative derivation by sheafification. The
constructions `asBaseSheaf` and `baseFunctor` regard the local sections of an
`𝒪_Y`-module as `A`-modules via the structure map, with the same restriction
maps.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
namespace AlgebraicGeometry.Scheme.Modules.DeRham

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A))

/-- Actual relative differential sheaf on Y, defined by the sheafified
universal relative derivation, rather than differentials of Γ(Y). -/
noncomputable abbrev oneForms : Y.Modules :=
  RingedSpace.Hom.differentials f.toShHom

/-- Retain every local section and restriction map while viewing an
O_Y-module as a sheaf of A-modules through the specified structure map. -/
noncomputable def asBaseSheaf (M : Y.Modules) : TopCat.Sheaf (ModuleCat.{u} A) Y.toTopCat :=
  (sheafCompose (Opens.grothendieckTopology Y.toTopCat)
    (ModuleCat.restrictScalars (Scheme.Hom.globalSectionsMap f))).obj
      ((SheafOfModules.forgetToSheafModuleCat Y.ringCatSheaf (op ⊤)
        (initialOpOfTerminal isTerminalTop)).obj M)

end AlgebraicGeometry.Scheme.Modules.DeRham

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
namespace AlgebraicGeometry.Scheme.Modules.DeRham

variable {A : Type u} [CommRing A] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of A))
variable (M : Y.Modules)

/-- Restriction of scalars as an actual functor on all local sections. -/
noncomputable def baseFunctor : Y.Modules ⥤ TopCat.Sheaf (ModuleCat.{u} A) Y.toTopCat := by
  letI : PreservesLimitsOfSize.{u, u}
      (ModuleCat.restrictScalars.{u} (Scheme.Hom.globalSectionsMap f)) :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u}
      (Scheme.Hom.globalSectionsMap f)).rightAdjoint_preservesLimits
  let hCompose : (Opens.grothendieckTopology Y.toTopCat).HasSheafCompose
      (ModuleCat.restrictScalars.{u} (Scheme.Hom.globalSectionsMap f)) :=
    hasSheafCompose_of_preservesLimitsOfSize
      (F := ModuleCat.restrictScalars.{u} (Scheme.Hom.globalSectionsMap f))
      (Opens.grothendieckTopology Y.toTopCat)
  exact
    SheafOfModules.forgetToSheafModuleCat Y.ringCatSheaf (op ⊤)
        (initialOpOfTerminal isTerminalTop) ⋙
      @sheafCompose _ _ _ _ _ _ (Opens.grothendieckTopology Y.toTopCat)
        (ModuleCat.restrictScalars.{u} (Scheme.Hom.globalSectionsMap f)) hCompose

end AlgebraicGeometry.Scheme.Modules.DeRham
