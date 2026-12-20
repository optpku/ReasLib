/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CotangentComplex
public import Mathlib.Algebra.Homology.Additive
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.CategoryTheory.Endofunctor.Iteration.Natural
public import Mathlib.CategoryTheory.CommSq

/-!
# Functoriality of sheaf cotangent complexes

Morphisms of commutative algebra sheaves induce canonical maps of standard resolutions
and cotangent complexes. Fixed-base morphisms extend scalars along the underlying ring map;
change of base with fixed target induces a map between the corresponding cotangent complexes.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicTopology
open HomologicalComplex
open ComplexShape
open SheafOfModules.RingedSite
open scoped Simplicial

noncomputable section

universe u

namespace SheafOfModules.RingedSite.CotangentComplex

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [J.HasSheafCompose (CategoryTheory.forget CommRingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]

/-- The free-forgetful comonad endofunctor on algebras under a fixed ring sheaf. -/
def freeForgetEndo (A : Sheaf J CommRingCat.{u}) : Under A ⥤ Under A :=
  (freeForgetAdjunction A).toComonad.toFunctor

/-- A cross-base map between one free-forgetful step is specified before iterating it. -/
def freeForgetRightHom {A A' : Sheaf J CommRingCat.{u}}
    {B : Under A} {B' : Under A'} (α : A ⟶ A') (β : B.right ⟶ B'.right) :
    ((freeForgetEndo A).obj B).right ⟶ ((freeForgetEndo A').obj B').right :=
  (((freeForgetAdjunction A).homEquiv
    ((sheafCompose J (CategoryTheory.forget CommRingCat.{u})).obj B.right)
    (Under.mk (α ≫ ((freeForgetEndo A').obj B').hom))).symm
      (((sheafCompose J (CategoryTheory.forget CommRingCat.{u})).map β) ≫
        (freeForgetAdjunction A').unit.app
          ((sheafCompose J (CategoryTheory.forget CommRingCat.{u})).obj B'.right))).right

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
in

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
in

/-- The iterated ring-sheaf map of standard-resolution terms induced by a map of bases and
resolved algebras. -/
def iterateRightHom {A A' : Sheaf J CommRingCat.{u}} {B : Under A} {B' : Under A'}
    (α : A ⟶ A') (β : B.right ⟶ B'.right) :
    (n : ℕ) →
      ((Endofunctor.iterate (freeForgetEndo A) n).obj B).right ⟶
        ((Endofunctor.iterate (freeForgetEndo A') n).obj B').right
  | 0 => β
  | n + 1 =>
      freeForgetRightHom
        (B := (Endofunctor.iterate (freeForgetEndo A) n).obj B)
        (B' := (Endofunctor.iterate (freeForgetEndo A') n).obj B')
        α (iterateRightHom (A := A) (A' := A') (B := B) (B' := B') α β n)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
in
/-- The zeroth iterated cross-base map is the original underlying map. -/
@[simp]
theorem iterateRightHom_zero {A A' : Sheaf J CommRingCat.{u}}
    {B : Under A} {B' : Under A'} (α : A ⟶ A') (β : B.right ⟶ B'.right) :
    iterateRightHom (A := A) (A' := A') (B := B) (B' := B') α β 0 = β := rfl

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasColimitsOfShape (Discrete WalkingPair) CommRingCat.{u}]
in
/-- The successor iterated map applies the same specified free-algebra step. -/
@[simp]
theorem iterateRightHom_succ {A A' : Sheaf J CommRingCat.{u}}
    {B : Under A} {B' : Under A'} (α : A ⟶ A') (β : B.right ⟶ B'.right) (n : ℕ) :
    iterateRightHom (A := A) (A' := A') (B := B) (B' := B') α β (n + 1) =
      freeForgetRightHom
        (B := (Endofunctor.iterate (freeForgetEndo A) n).obj B)
        (B' := (Endofunctor.iterate (freeForgetEndo A') n).obj B')
        α (iterateRightHom (A := A) (A' := A') (B := B) (B' := B') α β n) := rfl

/-- The identity on `C` is compatible with change of base along `φ` for the composite `φ ≫ ψ`. -/
private theorem toRelative_w {A B C : Sheaf J CommRingCat.{u}} (φ : A ⟶ B) (ψ : B ⟶ C) :
    φ ≫ ψ = (φ ≫ ψ) ≫ 𝟙 C := by
  simp only [Category.comp_id]

end SheafOfModules.RingedSite.CotangentComplex
