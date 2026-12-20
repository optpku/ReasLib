/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FinitePart.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import Mathlib.CategoryTheory.Sites.LocallyInjective

/-! # Covariance of finite-part sheaves along open immersions -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace FinitePart.Point

/-- A morphism over the target induces the comparison of fibre products with a test scheme. -/
def mapHom {S : Scheme.{u}} {X' X Y : AlgebraicSpace S} {f' : X' ⟶ Y} {f : X ⟶ Y}
    (j : X' ⟶ X) (hcomm : j ≫ f = f') {T : Over S} (a : ofOver T ⟶ Y) :
    pullback a f' ⟶ pullback a f :=
  pullback.lift (pullback.fst a f') (pullback.snd a f' ≫ j) (by
    rw [Category.assoc, hcomm]
    exact pullback.condition)

/-- The comparison of fibre products preserves the first projection. -/
theorem mapHom_fst {S : Scheme.{u}} {X' X Y : AlgebraicSpace S} {f' : X' ⟶ Y}
    {f : X ⟶ Y} (j : X' ⟶ X) (hcomm : j ≫ f = f') {T : Over S} (a : ofOver T ⟶ Y) :
    mapHom j hcomm a ≫ pullback.fst a f = pullback.fst a f' := by
  apply pullback.lift_fst

/-- The second projection of the comparison is the original projection followed by the given morphism. -/
theorem mapHom_snd {S : Scheme.{u}} {X' X Y : AlgebraicSpace S} {f' : X' ⟶ Y}
    {f : X ⟶ Y} (j : X' ⟶ X) (hcomm : j ≫ f = f') {T : Over S} (a : ofOver T ⟶ Y) :
    mapHom j hcomm a ≫ pullback.snd a f = pullback.snd a f' ≫ j := by
  apply pullback.lift_snd

end FinitePart.Point

end AlgebraicGeometry.AlgebraicSpace
