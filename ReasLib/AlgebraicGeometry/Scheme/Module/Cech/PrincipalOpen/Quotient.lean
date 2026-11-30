/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cech.PrincipalOpen.Derived

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape TopologicalSpace

noncomputable section

universe u

namespace ModuleCech.LocalCohomology

variable {X : Scheme.{u}}

/-- A module morphism acts diagonally on a finite direct sum. -/
noncomputable def sectionSumMap {c : ℕ} {ℱ 𝒢 : X.Modules} (φ : ℱ ⟶ 𝒢) :
    (Scheme.Modules.toRingedSpace X).obj (⨁ (fun _ : Fin c ↦ ℱ)) ⟶
      (Scheme.Modules.toRingedSpace X).obj (⨁ (fun _ : Fin c ↦ 𝒢)) :=
  (Scheme.Modules.toRingedSpace X).map
    (biproduct.lift fun i ↦ biproduct.π (fun _ : Fin c ↦ ℱ) i ≫ φ)

/-- Restriction of a module sheaf to the common zero locus. -/
noncomputable def pullbackFunctor {c : ℕ} (f : Fin c → Γ(X, ⊤)) :
    X.Modules ⥤ SheafOfModules.{u}
      (SheafOfModules.OpenSubset.Restriction.onSite
        (SheafOfModules.ClosedSubset.ringSheaf
          X.toRingedSpace.ringCatSheaf (ModuleCech.ofSectionsZeroLocus f))) :=
  Scheme.Modules.toRingedSpace X ⋙ SheafOfModules.ClosedSubset.pullback
    X.toRingedSpace.ringCatSheaf (ModuleCech.ofSectionsZeroLocus f)

end ModuleCech.LocalCohomology

end
