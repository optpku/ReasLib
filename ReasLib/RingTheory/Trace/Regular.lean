/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/NormTrace.lean
-/

module

public import Mathlib.RingTheory.Trace.Defs
import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import ReasLib.LinearAlgebra.Dimension.FreeRank
import ReasLib.Tactic.StacksAttribute

/-! # Trace of left multiplication over a commutative semiring -/

@[expose] public section

open LinearMap (mul)
open Module Matrix

namespace Algebra

/-- **Stacks 0BIF** (trace).
The trace of an `R`-algebra `S`, defined as the linear-map trace of left multiplication
`mul R S : S →ₗ[R] End R S`. This works for any `R`-algebra (no commutativity or finite-freeness
assumption on `S`); it agrees with `Algebra.trace R S` whenever the latter is defined. -/
@[stacks 0BIF "trace"]
noncomputable def regularTrace (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S] : S →ₗ[R] R :=
  (LinearMap.trace R S).comp (mul R S)

/-- For commutative `S`, `regularTrace` agrees definitionally with `Algebra.trace`. -/
theorem trace_eq_regularTrace (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    trace R S = regularTrace R S := rfl

/-- Computation of `regularTrace R S s` via the matrix trace of `leftMulMatrix b s` in any basis `b`. -/
theorem regularTrace_eq_matrix_trace {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R S) (s : S) :
    regularTrace R S s = (leftMulMatrix b s).trace := by
  simp [regularTrace, LinearMap.trace_eq_matrix_trace _ b, leftMulMatrix_apply]

/-- The trace of `algebraMap R S x` is `finrank R S • x`. -/
@[simp] theorem regularTrace_algebraMap {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    [Free R S] (x : R) :
    regularTrace R S (algebraMap R S x) = finrank R S • x := by
  by_cases H : ∃ s : Finset S, Nonempty (Basis s R S)
  swap
  · simp [finrank_eq_zero_of_not_exists_basis_finset H, regularTrace, LinearMap.trace, H]
  have := Module.Finite.of_basis H.choose_spec.some
  nontriviality R
  have b := Module.finBasis' R S
  rw [regularTrace_eq_matrix_trace b, AlgHom.commutes, Matrix.algebraMap_eq_diagonal, trace_diagonal]
  simp

/-- The trace of `R` over itself is the identity. -/
@[simp] theorem regularTrace_self (R : Type*) [CommSemiring R] : regularTrace R R = .id := by
  ext; simp [regularTrace_eq_matrix_trace (.singleton (Fin 1) R)]

end Algebra
