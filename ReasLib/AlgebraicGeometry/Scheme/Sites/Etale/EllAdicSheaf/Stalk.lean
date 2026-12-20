/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf

/-!
# Geometric stalks of ℚ_[ℓ]-sheaves

The geometric stalk of a `ℤ_[ℓ]`-sheaf is the inverse limit of the component
stalks at a geometric point, with `ℤ_[ℓ]`-action by residue nsmul. The stalk of
`F' ⊗ ℚ_[ℓ]` is that module after extending scalars to `ℚ_[ℓ]`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open GrothendieckTopology.Point

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace ZEllSheaf

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- The geometric stalk of a stage at a geometric point, as an abelian group. -/
def componentStalk (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (n : ℕ) :
    AddCommGrpCat.{u} :=
  (GeometricPoint.toSmallEtalePoint x).sheafFiber.obj (F.stage n)

/-- The inverse system of geometric component stalks at a geometric point. -/
def componentStalkSystem (F : ZEllSheaf X ℓ) (x : GeometricPoint X) :
    SequentialInverseSystem AddCommGrpCat.{u} :=
  F.system ⋙ (GeometricPoint.toSmallEtalePoint x).sheafFiber

/-- The geometric stalk of a `ℤ_[ℓ]`-sheaf, as the inverse limit of its component stalks. -/
def stalk (F : ZEllSheaf X ℓ) (x : GeometricPoint X) : AddCommGrpCat.{u} :=
  limit (F.componentStalkSystem x)

/-- The cone projection from the geometric stalk onto a component stalk. -/
def stalk_π (F : ZEllSheaf X ℓ) (x : GeometricPoint X) (n : ℕ) :
    F.stalk x ⟶ F.componentStalk x n :=
  limit.π (F.componentStalkSystem x) (op n)

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale
