/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter

/-!
# Cyclotomic Tate twists of finite-ring modules

The cyclotomic character acts by central prime-ring scalars.
-/

@[expose] public section

open CategoryTheory
open scoped MonoidAlgebra

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.Etale

variable {Λ : Type (u + 1)} [Ring Λ] [Finite Λ]

/-- A finite ring has nonzero cardinality. -/
theorem natCard_ne_zero_of_finite_ring : NeZero (Nat.card Λ) :=
  ⟨by
    have : Nonempty Λ := ⟨0⟩
    exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩⟩

/-- Finite rings have nonzero cardinality, as a typeclass instance. -/
instance instNeZero_natCard : NeZero (Nat.card Λ) :=
  natCard_ne_zero_of_finite_ring

variable {G : Type v} [Group G]

/-- Multiplication by a central unit of `Λ` as a `Λ`-linear endomorphism. -/
def unitsSMulEnd {P : Type w} [AddCommGroup P] [Module Λ P] (u : Λˣ)
    (hu : ∀ r : Λ, Commute (u : Λ) r) :
    Module.End Λ P where
  toFun p := (u : Λ) • p
  map_add' := fun x y ↦ smul_add (u : Λ) x y
  map_smul' := fun r p ↦ by
    simpa only [RingHom.id_apply, smul_smul] using congrArg (fun a : Λ ↦ a • p) (hu r).eq

end AlgebraicGeometry.Scheme.Etale
