/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Artinian/Module.lean
-/

module

public import Mathlib.RingTheory.Artinian.Module

/-! # Simple modules over Artinian rings and finite algebras
-/

@[expose] public section

universe u

/-- A nonzero module over an Artinian ring contains a simple submodule. -/
@[stacks 0746 "(2)"]
theorem IsArtinianRing.exists_simpleSubmodule (A M : Type*) [Ring A] [Nontrivial M] [AddCommGroup M]
    [Module A M] [IsArtinianRing A] : ∃ (p : Submodule A M), IsSimpleModule A p := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have : Nontrivial (Submodule.span A {m}) :=
    ⟨⟨⟨m, Submodule.mem_span_singleton_self m⟩, ⟨0, by simp [hm]⟩⟩⟩
  obtain ⟨a, ha⟩ := IsAtomic.exists_atom (Submodule A (Submodule.span A {m}))
  have : IsSimpleModule A a := isSimpleModule_iff_isAtom.mpr ha
  exact ⟨a.map (Submodule.span A {m}).subtype,
    IsSimpleModule.congr (a.equivMapOfInjective _ (Submodule.injective_subtype _)).symm⟩

/-- The regular module of a nontrivial Artinian ring contains a simple module
in the universe of the ring. -/
@[stacks 0746 "(1)"]
theorem IsArtinianRing.exists_simpleModule (A : Type u) [Ring A] [Nontrivial A] [IsArtinianRing A] :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module A M), IsSimpleModule A M := by
  obtain ⟨p, hp⟩ := IsArtinianRing.exists_simpleSubmodule A A
  exact ⟨p, inferInstance, inferInstance, hp⟩

/-- A simple module over a finite algebra is finite over its base semiring. -/
@[stacks 0746 "(3)"]
theorem Module.Finite.of_isSimpleModule (k A M : Type*) [CommSemiring k] [Ring A] [Algebra k A]
    [Module.Finite k A] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [IsSimpleModule A M] : Module.Finite k M := by
  have : Nontrivial M := IsSimpleModule.nontrivial A M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  exact ⟨Submodule.FG.restrictScalars (IsSimpleModule.span_singleton_eq_top A hm ▸
    Submodule.fg_span_singleton m)⟩
