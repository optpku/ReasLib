/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.Definition

/-!
# Finite-coefficient Galois Tate twists

This leaf owns the Tate twist `M(-1)` of a discrete continuous module, by twisting the
action by the inverse of a cyclotomic character.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Action.ModuleCat

noncomputable section

universe u v w

variable {Λ : Type u} [CommRing Λ]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {n : ℕ} [NeZero n]

/-- The Tate-twisted action of `g` on a discrete module, multiplying the original action
by the inverse of a modular character `χ : G →* (ZMod n)ˣ`. -/
def tateTwistEnd (χ : G →* (ZMod n)ˣ) (M : DiscreteModuleCat Λ G) (g : G) :
    M.obj.V ⟶ M.obj.V :=
  ModuleCat.ofHom (LinearMap.lsmul Λ M.obj.V (((χ g)⁻¹).val.val : Λ)) ≫ M.obj.ρ g

