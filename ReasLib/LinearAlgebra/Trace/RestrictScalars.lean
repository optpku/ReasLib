/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/NormTrace.lean
-/

module

public import ReasLib.RingTheory.Trace.Regular
import Mathlib.RingTheory.Norm.Transitivity

/-! # Trace under restriction of scalars for free modules over commutative semirings -/

@[expose] public section

open LinearMap (mul)
open Module Matrix Algebra

/-- If `A` is nontrivial, free over `S` and finite over `R` in a tower, then `S` is finite
over `R`. -/
theorem Module.Finite.of_free_tower_of_nontrivial (R S A : Type*) [CommSemiring R] [Semiring S]
    [Algebra R S] [AddCommMonoid A] [Module S A] [Module R A] [IsScalarTower R S A]
    [Module.Free S A] [Nontrivial A] [Module.Finite R A] : Module.Finite R S := by
  obtain ⟨i⟩ := (Free.chooseBasis S A).index_nonempty
  exact .of_surjective (((Free.chooseBasis S A).coord i).restrictScalars R)
    fun s ↦ ⟨s • Free.chooseBasis S A i, by simp⟩

/-- **Stacks 0BII** (trace).
In a tower `R ⊆ S ⊆ A` of free extensions, the `R`-trace of an `S`-linear endomorphism
`f : A →ₗ[S] A` factors through the `S`-trace: it equals `regularTrace R S` applied to `f.trace S A`.
This expresses the transitivity of trace at the level of endomorphisms. No finiteness is
assumed: if `S` is not finite over `R` or `A` is not finite over `S`, both sides are `0`. -/
@[stacks 0BII "trace"]
theorem LinearMap.trace_restrictScalars (R : Type*) {S A : Type*}
    [CommSemiring R] [CommSemiring S] [AddCommMonoid A]
    [Algebra R S] [Module S A] [Module R A] [IsScalarTower R S A]
    [Module.Free R S] [Module.Free S A]
    (f : A →ₗ[S] A) : (f.restrictScalars R).trace R A = regularTrace R S (f.trace S A) := by
  have hA : ¬ (∃ s : Finset A, Nonempty (Basis s R A)) → LinearMap.trace R A
      (f.restrictScalars R) = 0 := fun h ↦ by simp [LinearMap.trace, h]
  by_cases hSA : Module.Finite S A
  swap
  · have hS : ¬ ∃ s : Finset A, Nonempty (Basis s S A) := fun ⟨_, ⟨b⟩⟩ ↦ hSA (.of_basis b)
    rw [hA fun ⟨_, ⟨b⟩⟩ ↦ hSA (have := Module.Finite.of_basis b;
      .of_restrictScalars_finite R S A)]
    simp [LinearMap.trace, hS]
  by_cases hRS : Module.Finite R S
  swap
  · cases subsingleton_or_nontrivial A
    · simp [Subsingleton.elim f 0]
    have hS : ¬ ∃ s : Finset S, Nonempty (Basis s R S) := fun ⟨_, ⟨b⟩⟩ ↦ hRS (.of_basis b)
    rw [hA fun ⟨_, ⟨b⟩⟩ ↦ ?_]
    · simp [regularTrace, LinearMap.trace, hS]
    have := Module.Finite.of_basis b
    exact hRS (Module.Finite.of_free_tower_of_nontrivial R S A)
  let b := Module.finBasis' R S
  let c := Module.finBasis' S A
  rw [LinearMap.trace_eq_matrix_trace _ (b.smulTower c), LinearMap.trace_eq_matrix_trace _ c,
    regularTrace_eq_matrix_trace b]
  simp [Matrix.trace, LinearMap.toMatrix_apply, leftMulMatrix_apply, Matrix.sum_apply, mul_comm,
    Fintype.sum_prod_type]

/-- **Stacks 0BIJ** (trace).
Transitivity of trace in a tower of free extensions:
`regularTrace R S ∘ regularTrace S A = regularTrace R A`. -/
@[stacks 0BIJ "trace"]
theorem Algebra.regularTrace_trans (R S : Type*) {A : Type*}
    [CommSemiring R] [CommSemiring S] [Semiring A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
    [Module.Free R S] [Module.Free S A]
    (x : A) : regularTrace R S (regularTrace S A x) = regularTrace R A x := (LinearMap.trace_restrictScalars R (mul S A x)).symm
