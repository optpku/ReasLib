/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Grothendieck
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Basic
public import ReasLib.Topology.Opens.Instances
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Limits.ExactFunctor

/-!
# Derived global sections of modules on ringed spaces

This leaf adds the unbounded total right derived functor to the ordinary module-valued
global-sections API in `Module.GlobalSections`.
-/

@[expose] public section

open CategoryTheory ComplexShape Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

namespace Module.Derived.GlobalSections

/-- Ordinary global sections of a module sheaf, after forgetting scalars, are canonically the
global sections of its underlying additive sheaf. -/
@[stacks 08C1 "module global sections and underlying sheaf sections"]
noncomputable def additiveIso (X : RingedSpace.{u}) :
    (moduleGlobalSectionsFunctor X ⋙
      forget₂ (ModuleCat (globalSectionsRing X)) AddCommGrpCat.{u}) ≅
      SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X) ⋙
        Sheaf.Γ (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u} := by
  -- Local instance justification (defeq pin): `ΓNatIsoSheafSections` is indexed by the chosen
  -- terminal-arrow family, and this canonical family is the top-open morphism on `Opens X`.
  letI : ∀ U : Opens X.carrier, Nonempty (U ⟶ (⊤ : Opens X.carrier)) := fun U ↦
    ⟨homOfLE le_top⟩
  change
    (SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X) ⋙
      (sheafToPresheaf (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}).flip.obj
        (op (⊤ : Opens X.carrier))) ≅
      SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X) ⋙
        Sheaf.Γ (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}
  exact Functor.isoWhiskerLeft (SheafOfModules.toSheaf (RingedSpace.ringCatSheaf X))
    ((Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X.carrier)
      AddCommGrpCat.{u} (Preorder.isTerminalTop (Opens X.carrier))).symm)

end Module.Derived.GlobalSections

end AlgebraicGeometry.RingedSpace

namespace AlgebraicGeometry.RingedSpace

end AlgebraicGeometry.RingedSpace
