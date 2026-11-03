/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.StalkGaloisSet
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

open CategoryTheory Opposite
open CategoryTheory.Action ModuleCat
open AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

set_option backward.isDefEq.respectTransparency false in
/-- Changing coefficients commutes with the map on presheaf fibers induced by a map of points. -/
private theorem stalkGaloisModule_fiberCompIso_naturality
    {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {Φ Ψ : GrothendieckTopology.Point.{u} J} [LocallySmall.{u} C]
    {A B : Type*} [Category* A] [Category* B]
    [Limits.HasColimitsOfSize.{u, u} A] [Limits.HasColimitsOfSize.{u, u} B]
    (T : A ⥤ B) [Limits.PreservesFilteredColimitsOfSize.{u, u} T]
    (f : Φ ⟶ Ψ) (P : Cᵒᵖ ⥤ A) :
    f.presheafFiber.app (P ⋙ T) ≫ (Φ.presheafFiberCompIso T).hom.app P =
      (Ψ.presheafFiberCompIso T).hom.app P ≫ T.map (f.presheafFiber.app P) := by
  apply Ψ.presheafFiber_hom_ext
  intro U x
  simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc_assoc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberCompIso_hom_app,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberCompIso_hom_app_assoc, ← T.map_comp]

end AlgebraicGeometry.Scheme.Etale
