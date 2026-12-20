/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.CharacterModule.Evaluation
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Character modules for compact duality

`CompactCharacters.Roots` is the subgroup of `ℚ/ℤ` killed by `n`, equipped with
the discrete topology. The module also gives the character group of a module
over a finite commutative ring its coefficient-module structure, with evaluation
at an element and the contravariant map given by precomposition with a linear map.
-/

@[expose] public section

noncomputable section

universe u v

namespace CompactCharacters

/-- The finite annihilator in Q/Z, not Q/Z with an assumed compact topology. -/
def Roots (n : ℕ) := {x : AddCircle (1 : ℚ) // n • x = 0}

instance (n : ℕ) : TopologicalSpace (Roots n) := ⊥
instance (n : ℕ) : DiscreteTopology (Roots n) := ⟨rfl⟩

variable (Λ : Type u) [CommRing Λ] [Finite Λ]
variable (M : Type v) [AddCommGroup M] [Module Λ M]

/-- Keep this compact view separate from discrete character modules. -/
def Dual (Λ : Type u) (M : Type v) [AddCommGroup M] := CharacterModule M

instance : AddCommGroup (Dual Λ M) := inferInstanceAs (AddCommGroup (CharacterModule M))
instance : Module Λ (Dual Λ M) := inferInstanceAs (Module Λ (CharacterModule M))

def evalAt (m : M) : Dual Λ M →+ AddCircle (1 : ℚ) :=
  { toFun := fun χ ↦ (show CharacterModule M from χ) m
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }

/-- Precomposition on actual characters. -/
def map {N : Type v} [AddCommGroup N] [Module Λ N] (f : M →ₗ[Λ] N) :
    Dual Λ N →ₗ[Λ] Dual Λ M := CharacterModule.dual f

end CompactCharacters
