/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Morita/SimpleRing.lean
-/

module

public import ReasLib.Algebra.CentralSimple.SimpleModule.Uniqueness
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

@[expose] public section

/-! # Direct sums over simple Artinian rings

Every module is a direct sum of copies of a fixed simple module. For finite modules over
a finite-dimensional simple algebra, an isomorphism exists exactly when the dimensions agree.
-/

universe u v w w'

namespace IsSimpleModule

variable {A : Type v} [Ring A] [IsSimpleRing A] [IsArtinianRing A]
  {M : Type w} {N : Type w'} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [IsSimpleModule A M]

/-- Over a simple Artinian ring, every simple submodule of `N` has type `M`. -/
theorem isIsotypicOfType : IsIsotypicOfType A N M := by
  intro S hS
  exact IsSimpleModule.nonempty_linearEquiv

/-- An arbitrary module is a direct sum of copies of any fixed simple module. -/
theorem nonempty_linearEquiv_finsupp : ∃ ι : Type w', Nonempty (N ≃ₗ[A] (ι →₀ M)) := by
  have : IsSemisimpleRing A := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr inferInstance
  exact (isIsotypicOfType (A := A) (N := N) (M := M)).linearEquiv_finsupp

/-- For a finite module the direct sum has a finite index. -/
@[stacks 074E]
theorem nonempty_linearEquiv_fin_fun [Module.Finite A N] :
    ∃ n : ℕ, Nonempty (N ≃ₗ[A] (Fin n → M)) := by
  have : IsSemisimpleRing A := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr inferInstance
  exact (isIsotypicOfType (A := A) (N := N) (M := M)).linearEquiv_fun

end IsSimpleModule

namespace IsSimpleRing

variable {k : Type u} {A : Type v} [Field k] [Ring A] [IsSimpleRing A]
  {M : Type w} {N : Type w'} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Decomposition over a simple Artinian ring, including the zero module. -/
@[stacks 074E "(2)"]
theorem exists_linearEquiv_finsupp [IsArtinianRing A] :
    ∃ (S : Type v) (_ : AddCommGroup S) (_ : Module A S) (_ : IsSimpleModule A S)
      (ι : Type w), Nonempty (M ≃ₗ[A] (ι →₀ S)) := by
  obtain ⟨S, hS⟩ := IsArtinianRing.exists_simpleSubmodule A A
  obtain ⟨ι, e⟩ := IsSimpleModule.nonempty_linearEquiv_finsupp (A := A) (M := S) (N := M)
  exact ⟨S, inferInstance, inferInstance, hS, ι, e⟩

variable [Algebra k A] [FiniteDimensional k A]

/-- For a finite-dimensional algebra the simple summand can be taken over the base field. -/
@[stacks 074E "(2)"]
theorem exists_linearEquiv_finsupp_of_finite :
    ∃ (S : Type v) (_ : AddCommGroup S) (_ : Module k S) (_ : Module A S)
      (_ : IsScalarTower k A S) (_ : IsSimpleModule A S) (ι : Type w),
      Nonempty (M ≃ₗ[A] (ι →₀ S)) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  obtain ⟨S, hS⟩ := IsArtinianRing.exists_simpleSubmodule A A
  obtain ⟨ι, e⟩ := IsSimpleModule.nonempty_linearEquiv_finsupp (A := A) (M := S) (N := M)
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, hS, ι, e⟩

variable [Module k M] [IsScalarTower k A M] [Module k N] [IsScalarTower k A N]

/-- Finite modules over a finite-dimensional simple algebra are classified by dimension. -/
@[stacks 074E "(3)"]
theorem linearEquiv_iff_finrank_eq [Module.Finite A M] [Module.Finite A N] :
    Nonempty (M ≃ₗ[A] N) ↔ Module.finrank k M = Module.finrank k N := by
  constructor
  · rintro ⟨e⟩
    exact (e.restrictScalars k).finrank_eq
  · intro h
    have : IsArtinianRing A := IsArtinianRing.of_finite k A
    obtain ⟨S, hS⟩ := IsArtinianRing.exists_simpleSubmodule A A
    have : Nontrivial ↥S := IsSimpleModule.nontrivial A ↥S
    have : FiniteDimensional k ↥S := Module.Finite.of_isSimpleModule k A ↥S
    obtain ⟨m, ⟨eM⟩⟩ := IsSimpleModule.nonempty_linearEquiv_fin_fun (A := A) (M := S) (N := M)
    obtain ⟨n, ⟨eN⟩⟩ := IsSimpleModule.nonempty_linearEquiv_fin_fun (A := A) (M := S) (N := N)
    rw [(eM.restrictScalars k).finrank_eq, (eN.restrictScalars k).finrank_eq] at h
    have hmn : m = n := by
      apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := k) (M := ↥S))
      simpa [Module.finrank_pi_fintype] using h
    subst n
    exact ⟨eM.trans eN.symm⟩

end IsSimpleRing
