/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.SpaceComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quasicoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.FunctorPoints
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Stackification.HomSize
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.LocalEquivalence.Extension

/-! # Equivariant quasi-coherent modules and quotient stacks -/

@[expose] public section
set_option backward.privateInPublic true
open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.GroupoidsOver AlgebraicGeometry.GroupoidAlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.ObjectProperty CategoryTheory.Sheaf.InternalModule CategoryTheory.Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory
noncomputable section
universe u
namespace AlgebraicGeometry.GroupoidsOver.QCoh
variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)

/-- A preimage section of a fixed linear map, with zero on an empty fibre. -/
private def inverseSection {R : Type u} [Ring R] {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (y : N) : M := by
  classical
  exact if h : ∃ x, f x = y then h.choose else 0

private theorem inverseSection_left {R : Type u} [Ring R]
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hf : Function.Bijective f) :
    Function.LeftInverse (inverseSection f) f := by
  intro x
  dsimp [inverseSection]
  rw [dite_eq_left ⟨x, rfl⟩]
  exact hf.1 (Exists.choose_spec (⟨x, rfl⟩ : ∃ y, f y = f x))

private theorem inverseSection_right {R : Type u} [Ring R]
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hf : Function.Bijective f) :
    Function.RightInverse (inverseSection f) f := by
  intro y
  dsimp [inverseSection]
  rw [dite_eq_left (hf.2 y)]
  exact Exists.choose_spec (hf.2 y)

end AlgebraicGeometry.GroupoidsOver.QCoh
