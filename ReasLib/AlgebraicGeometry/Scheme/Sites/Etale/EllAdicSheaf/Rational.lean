/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.NumberTheory.Padics.RingHoms
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.EllAdicSheaf.Limits
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization

/-!
# Torsion ℤ_[ℓ]-sheaves and Hom of ℚ_[ℓ]-sheaves

A `ℤ_[ℓ]`-sheaf is torsion when some power `ℓ ^ n • 𝟙` vanishes. Morphisms of
`ℚ_[ℓ]`-sheaves are morphisms of `ℤ_[ℓ]`-sheaves after extending scalars from
`ℤ_[ℓ]` to `ℚ_[ℓ]`; the quotient functor is the identity on objects and this
scalar extension on morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Opposite
open CategoryTheory.Sheaf
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped ChangeOfRings TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale
namespace ZEllSheaf

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

/-- The endomorphism `ℓ ^ n : F ⟶ F` of a `ℤ_[ℓ]`-sheaf. -/
def nsmulHom (F : ZEllSheaf X ℓ) (n : ℕ) : Hom F F :=
  (ℓ ^ n) • 𝟙 F

/-- A `ℤ_[ℓ]`-sheaf is torsion when `ℓ ^ n : F ⟶ F` vanishes for some `n`. -/
def IsTorsion (F : ZEllSheaf X ℓ) : Prop :=
  ∃ n : ℕ, nsmulHom F n = 0

/-- The object property of torsion `ℤ_[ℓ]`-sheaves. -/
def torsion : ObjectProperty (ZEllSheaf X ℓ) :=
  fun F ↦ F.IsTorsion

end ZEllSheaf
end AlgebraicGeometry.Scheme.Etale

namespace AlgebraicGeometry.Scheme.Etale

/-- Rational ℓ-adic sheaves are represented by integral ℓ-adic sheaves,
with morphisms extended to the fraction field of the ℓ-adic integers. -/
def QEllSheaf (X : Scheme.{u}) (ℓ : ℕ) [Fact (Nat.Prime ℓ)] [IsNoetherian X]
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ (Y : Scheme.{u}) (V : Y.Etale),
      HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}] :=
  ZEllSheaf X ℓ

variable {X : Scheme.{u}} {ℓ : ℕ} [Fact (Nat.Prime ℓ)] [IsNoetherian X]
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ (Y : Scheme.{u}) (V : Y.Etale),
    HasWeakSheafify (Y.smallEtaleTopology.over V) AddCommGrpCat.{u}]

namespace ZEllSheaf

end ZEllSheaf

namespace QEllSheaf

/-- The integral sheaf representing an object of the rationalized category. -/
def toZEllSheaf (F : QEllSheaf X ℓ) : ZEllSheaf X ℓ := F

/-- Regard an integral sheaf as an object of the rationalized category. -/
def ofZEllSheaf (F : ZEllSheaf X ℓ) : QEllSheaf X ℓ := F

end QEllSheaf

namespace ZEllSheaf

end ZEllSheaf

namespace QEllSheaf

end QEllSheaf
end AlgebraicGeometry.Scheme.Etale
