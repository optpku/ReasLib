/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/QuadraticAlgebra/TraceNorm.lean
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import ReasLib.RingTheory.Discriminant.SquareClass
public import ReasLib.RingTheory.Trace.Regular

/-! # The trace, norm and discriminant class of a quadratic algebra
-/

@[expose] public section

open Algebra Polynomial Matrix

namespace QuadraticAlgebra

section comm_semiring
variable {R : Type*} [CommSemiring R] {a b : R} (z : QuadraticAlgebra R a b)

/-- The matrix of left multiplication by `z` in the standard basis `{1, ω}`. -/
theorem leftMulMatrix_basis_eq :
    leftMulMatrix (basis a b) z = !![z.re, a * z.im; z.im, z.re + b * z.im] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leftMulMatrix_eq_repr_mul]

end comm_semiring

section comm_ring
variable {R : Type*} [CommRing R] {a b : R} (z : QuadraticAlgebra R a b)

/-- The Mathlib `Algebra.trace` agrees with the explicit formula in `QuadraticAlgebra.trace`. -/
@[simp] theorem trace_eq : Algebra.regularTrace R _ z = z.trace := by
  simp only [regularTrace_eq_matrix_trace (basis a b), leftMulMatrix_basis_eq, trace_fin_two_of,
    trace_def]
  grind

/-- The Mathlib `Algebra.norm` agrees with the explicit `QuadraticAlgebra.norm`. -/
@[simp] theorem norm_eq : Algebra.norm R z = z.norm := z.det_toLinearMap_eq_norm

/-- The discriminant class of `QuadraticAlgebra R a b` is the class of `b ^ 2 + 4 * a`. -/
@[simp] theorem discriminantClass_eq : discriminantClass R (QuadraticAlgebra R a b) = .mk _ (b ^ 2 + 4 * a) := by
  simp only [← mk_discr_eq_discriminantClass (basis a b), discr, det_fin_two, Fin.isValue, traceMatrix_apply,
    basis_apply_zero, traceForm_apply, trace_eq_regularTrace, mul_one, trace_eq, trace_one,
    basis_apply_one, omega_mul_omega_eq_add, map_add, map_smul, smul_eq_mul, trace_omega, one_mul]
  ring_nf

end comm_ring

end QuadraticAlgebra
