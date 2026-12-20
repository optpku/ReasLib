/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommGeometricSource
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.MappedResolutionComparison

/-!
# Geometric base change of an arithmetic morphism

`geometricMap` sends a morphism of schemes over a field `k` to its base
change to an algebraic closure of `k`. It is the map between the defining
pullbacks induced by the original morphism and the identity on the base
change field. This supplies the geometric morphism used for cochain pullback.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Action.ModuleCat
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.SchemeOverField
noncomputable section
universe u

namespace NoncommGeometricCochainPullback
variable {k : Type u} [Field k]
variable (R : Type (u + 1)) [Ring R]
variable [∀ Y : Scheme.{u}, HasWeakSheafify Y.smallEtaleTopology (ModuleCat.{u + 1} R)]
variable [∀ {Y Z : Scheme.{u}} (g : Y ⟶ Z) (F : Z.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} R),
  (smallEtalePullback g).op.HasLeftKanExtension F]
variable {C D : SchemeOverField k} (f : D ⟶ C)
variable [CompactSpace C.left] [QuasiSeparatedSpace C.left]
variable [CompactSpace D.left] [QuasiSeparatedSpace D.left]

/-- The actual geometric base-change of the arithmetic over-field morphism. -/
def geometricMap : geometricBaseChange D ⟶ geometricBaseChange C :=
  pullback.map D.hom (FieldExtension.specMap k (AlgebraicClosure k))
    C.hom (FieldExtension.specMap k (AlgebraicClosure k)) f.left (𝟙 _) (𝟙 _)
    (by simpa using f.w.symm) (by simp)

variable [EnoughInjectives (Sheaf C.left.smallEtaleTopology (ModuleCat.{u + 1} R))]
variable [EnoughInjectives (Sheaf D.left.smallEtaleTopology (ModuleCat.{u + 1} R))]
variable {F : Sheaf C.left.smallEtaleTopology (ModuleCat.{u + 1} R)}
variable {F' : Sheaf D.left.smallEtaleTopology (ModuleCat.{u + 1} R)}
variable (a : (NoncommGeometricSource.modulePullback R f.left).obj F ⟶ F')

end NoncommGeometricCochainPullback
