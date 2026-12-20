/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point
public import ReasLib.AlgebraicGeometry.RingedSpace.Skyscraper
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stalks of module sheaves on a ringed point

The stalk of the module sheaf attached to an `R`-module is extension of scalars from `R` to
the unique stalk ring of `RingedPoint.of R`.  Both directions of the comparison are concrete:
the forward map takes the germ of the top-open value, while the inverse descends the
extension-of-scalars unit through the neighborhood colimit defining the stalk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace
open scoped AlgebraicGeometry ChangeOfRings

noncomputable section

universe u

namespace AlgebraicGeometry.RingedPoint.Module

variable (R : Type u) [CommRing R]

/-- Extension of scalars from `R` to the unique stalk ring of `RingedPoint.of R`. -/
@[stacks 01BH "extension to the stalk ring of a ringed point"]
noncomputable abbrev stalkExtensionFunctor :
    ModuleCat.{u} R ⥤
      ModuleCat.{u} ((RingedPoint.of R).presheaf.stalk RingedPoint.point) :=
  ModuleCat.extendScalars (RingedPoint.stalkIso R).inv.hom

/-- The underlying additive map from the top-open value of a point-module sheaf back to its
coefficient module. -/
@[stacks 01BH "top-open module-value projection"]
noncomputable def stalkTopValueToModule (M : ModuleCat.{u} R) :
    (forget₂
      (ModuleCat.{u} ((RingedPoint.ringCatSheaf R).obj.obj
        (op (⊤ : Opens RingedPoint.carrier)))) AddCommGrpCat.{u}).obj
        ((RingedPoint.Module.sheaf R M).val.obj (op ⊤)) ⟶
      (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M :=
  (forget₂
    (ModuleCat.{u} ((RingedPoint.ringCatSheaf R).obj.obj
      (op (⊤ : Opens RingedPoint.carrier)))) AddCommGrpCat.{u}).map
      (RingedPoint.Module.topValueIso R M).hom

/-- The additive map underlying the unit from a module to its scalar extension at the point
stalk. -/
@[stacks 01BH "extension-of-scalars unit at the point stalk"]
noncomputable def stalkExtensionUnit (M : ModuleCat.{u} R) :
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M ⟶
      (forget₂
        (ModuleCat.{u} ((RingedPoint.of R).presheaf.stalk RingedPoint.point))
          AddCommGrpCat.{u}).obj ((stalkExtensionFunctor R).obj M) :=
  (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).map
    ((ModuleCat.extendRestrictScalarsAdj
      (RingedPoint.stalkIso R).inv.hom).unit.app M)

/-- The top-open leg used to descend from the point-module stalk to scalar extension. -/
@[stacks 01BH "top-open inverse leg for the point-module stalk comparison"]
noncomputable def stalkComparisonInvTop (M : ModuleCat.{u} R) :
    (forget₂
      (ModuleCat.{u} ((RingedPoint.ringCatSheaf R).obj.obj
        (op (⊤ : Opens RingedPoint.carrier)))) AddCommGrpCat.{u}).obj
        ((RingedPoint.Module.sheaf R M).val.obj (op ⊤)) ⟶
      (forget₂
        (ModuleCat.{u} ((RingedPoint.of R).presheaf.stalk RingedPoint.point))
          AddCommGrpCat.{u}).obj ((stalkExtensionFunctor R).obj M) :=
  stalkTopValueToModule R M ≫ stalkExtensionUnit R M

/-- The neighborhood leg of the explicit inverse point-module stalk comparison. -/
@[stacks 01BH "neighborhood inverse leg for the point-module stalk comparison"]
noncomputable def stalkComparisonInvLeg (M : ModuleCat.{u} R)
    (U : (OpenNhds RingedPoint.point)ᵒᵖ) :
    (((OpenNhds.inclusion RingedPoint.point).op ⋙
      (RingedPoint.Module.sheaf R M).val.presheaf).obj U) ⟶
      (forget₂
        (ModuleCat.{u} ((RingedPoint.of R).presheaf.stalk RingedPoint.point))
          AddCommGrpCat.{u}).obj ((stalkExtensionFunctor R).obj M) :=
  eqToHom (congrArg
    (fun V ↦ (RingedPoint.Module.sheaf R M).val.presheaf.obj (op V))
    (pointOpen_eq_top U.unop.2)) ≫ stalkComparisonInvTop R M

end AlgebraicGeometry.RingedPoint.Module
