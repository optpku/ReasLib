import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Proposition_4_22
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_71181af55c4e24306b7f68fd





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/- This item is `source-facing`: it identifies the Fenchel conjugate of the quadratic norm
function. The `core/canonical` owners are already present upstream: `conjugate_function` from
Definition 4.1 for Fenchel conjugacy and `dualNorm` from Chapter 1 for the dual norm. The only
primitive data here are therefore the quadratic norm objective and its dual quadratic value; the
proposition is the source-facing bridge between those owner declarations. -/
recall conjugate_function
recall conjugate_function_apply
recall dualNorm
recall exists_dualNorm_eq_apply

/-  Helper for Proposition 4.22: each Fenchel objective value for
`x ↦ (1 / 2) * ‖x‖²` is bounded above by `(1 / 2) * ‖y‖_*²`. -/

lemma recovered_0
    (y : Module.Dual ℝ E) (x : E) :
    ((y x : EReal) - ((((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)) ≤
      ((((1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.quadraticFenchelObjective_le_halfDualNormSq
  | exact _root_.quadraticFenchelObjective_le_halfDualNormSq (y := y) (x := x)
  | solve | apply _root_.quadraticFenchelObjective_le_halfDualNormSq <;> assumption

#print axioms recovered_0

lemma recovered_1
    (y : Module.Dual ℝ E) (hy : 0 < dualNorm y) :
    ∃ u : E, ‖u‖ = 1 ∧ y u = dualNorm y := by
  first
  | exact _root_.existsUnitDualNormWitnessOfPos
  | exact _root_.existsUnitDualNormWitnessOfPos (y := y) (hy := hy)
  | solve | apply _root_.existsUnitDualNormWitnessOfPos <;> assumption

#print axioms recovered_1

lemma recovered_2
    (y : Module.Dual ℝ E) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_dual : y u = dualNorm y) :
    ((y (dualNorm y • u) : EReal) -
        ((((1 / 2 : ℝ) * ‖dualNorm y • u‖ ^ (2 : ℕ)) : ℝ) : EReal)) =
      ((((1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.quadraticFenchelObjective_eq_halfDualNormSq_atScaledWitness
  | exact _root_.quadraticFenchelObjective_eq_halfDualNormSq_atScaledWitness (y := y) (u := u) (hu_norm := hu_norm) (hu_dual := hu_dual)
  | solve | apply _root_.quadraticFenchelObjective_eq_halfDualNormSq_atScaledWitness <;> assumption

#print axioms recovered_2

theorem recovered_3
    (y : Module.Dual ℝ E) :
    conjugate_function (fun x : E ↦ ((((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)) y =
      ((((1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.half_squared_norm_conjugate_eq_half_dualNorm_sq
  | exact _root_.half_squared_norm_conjugate_eq_half_dualNorm_sq (y := y)
  | solve | apply _root_.half_squared_norm_conjugate_eq_half_dualNorm_sq <;> assumption

#print axioms recovered_3
end

section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/- Proposition 4.22 is source-facing on the dual owner `conjugate_function`, while later
inner-product-space arguments usually consume the textbook primal surface `f∗`. The theorem below
is therefore a `bridge/view` companion obtained by evaluating the source theorem along the Riesz
map `toDualMap ℝ E`. -/
recall conjugate_function_primal

/-  Primal-space companion to Proposition 4.22: on a finite-dimensional real inner product space,
the Fenchel conjugate of `x ↦ (1 / 2) * ‖x‖ ^ 2`, viewed through `toDualMap ℝ E`, is again
`x ↦ (1 / 2) * ‖x‖ ^ 2`. -/

theorem recovered_4
    (x : E) :
    ((fun z : E ↦ ((((1 / 2 : ℝ) * ‖z‖ ^ (2 : ℕ)) : ℝ) : EReal))∗) x =
      ((((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  first
  | exact _root_.conjugate_function_primal_half_squared_norm_eq_half_norm_sq
  | exact _root_.conjugate_function_primal_half_squared_norm_eq_half_norm_sq (x := x)
  | solve | apply _root_.conjugate_function_primal_half_squared_norm_eq_half_norm_sq <;> assumption

#print axioms recovered_4
end


end


end Recovery_F_71181af55c4e24306b7f68fd
