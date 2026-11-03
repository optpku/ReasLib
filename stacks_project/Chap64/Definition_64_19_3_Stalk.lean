/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.Point.Category
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Etale.ClosedPointFrobenius
public import stacks_project.Chap59.«59_56_0_1»
public import stacks_project.Chap64.Definition_64_19_1_FrobeniusStalk
public import stacks_project.Chap64.Remark_64_18_5
public import stacks_project.Chap64.Definition_64_18_6_Stalk

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Stalk.Rational
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Frobenius

/-!
# Q_ℓ-stalks and geometric Frobenius at closed points

Geometric stalks of a `ℤ_[ℓ]`-sheaf, extended to `ℚ_[ℓ]`, together with the
Galois action of the inverse of residue-field arithmetic Frobenius on the
canonical geometric point over a closed point.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Hom AlgebraicGeometry.SchemeOverField
open GrothendieckTopology.Point
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

variable {X : Scheme.{u}} [IsNoetherian X] {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf

namespace AlgebraicGeometry.Scheme.Etale.ZEllSheaf

variable {k : Type u} [Field k] [Fintype k]
variable {ℓ : ℕ} [Fact (Nat.Prime ℓ)]
variable {X : SchemeOverField k} [Scheme.Hom.FiniteType X.hom] [IsNoetherian X.left]
variable [HasSheafify X.left.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

#check (AlgebraicGeometry.Scheme.Etale.ZEllSheaf.componentStalkGaloisHom :
  ∀ (F : ZEllSheaf X.left ℓ) (x : closedPoints X.left)
    (σ : Gal(AlgebraicClosure (X.left.residueField x.1)/X.left.residueField x.1))
    (n : ℕ),
    F.componentStalk (geometricPointOverClosedPoint X x) n ⟶
      F.componentStalk (geometricPointOverClosedPoint X x) n)

#check (AlgebraicGeometry.Scheme.Etale.ZEllSheaf.componentStalkGaloisHom_spec :
  ∀ (F : ZEllSheaf X.left ℓ)
    (x : closedPoints X.left)
    (σ : Gal(AlgebraicClosure (X.left.residueField x.1)/X.left.residueField x.1))
    (n : ℕ),
    F.componentStalkGaloisHom x σ n =
      (Hom.sheafFiber
          ⟨geometricPointFiberMap (Ω := AlgebraicClosure (X.left.residueField x.1))
            (geometricPointOverClosedPoint X x).hom
            (geometricPointGaloisIsoClosed X x σ)⟩).app (F.stage n))

end AlgebraicGeometry.Scheme.Etale.ZEllSheaf
