import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_757c96eb69ec1191bd05e844

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name








-- Declarations for this item will be appended below by the statement pipeline.

universe u

noncomputable section

open Function

variable {E : Type u} [NormedAddCommGroup E]

attribute [local instance] Classical.propDecidable

/- Example 6.19 is `source-facing`: the public content is the radial proximal formula for the
norm penalty `x ↦ λ ‖x‖`, stated on the chapter owner `prox[...]`. Domain sampling against
Definition 6.1, Lemma 6.5 (1), Theorem 6.18, and Example 6.20 shows the owner split here:

- `source-facing`: the norm penalty `norm_penalty`,
- `core/canonical`: the chapter radial proximal owner `prox_norm_composition_eq_piecewise`,
- `bridge/view`: the scalar positive-ray owner `nonnegative_linear_penalty`.

The primitive data are only `lam` and the norm-based penalty itself; the scalar radial profile is
derived bridge data and should not remain as a parallel public owner in this file. -/

/-  The norm penalty `x ↦ λ ‖x‖`. -/

def recovered_0 (lam : ℝ) : E → EReal :=
  fun x ↦ ((lam * ‖x‖ : ℝ) : EReal)

/-  Evaluating `norm_penalty λ` at `x` gives the value `λ ‖x‖`. -/

example : @recovered_0 = @_root_.norm_penalty := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (lam : ℝ) (x : E) :
    norm_penalty lam x = ((lam * ‖x‖ : ℝ) : EReal) := by
  first
  | exact _root_.norm_penalty_apply
  | exact _root_.norm_penalty_apply (lam := lam) (x := x)
  | solve | apply _root_.norm_penalty_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (lam : ℝ) :
    norm_penalty lam = nonnegative_linear_penalty lam ∘ (norm : E → ℝ) := by
  first
  | exact _root_.norm_penalty_eq_nonnegative_linear_penalty_comp_norm
  | exact _root_.norm_penalty_eq_nonnegative_linear_penalty_comp_norm (lam := lam)
  | solve | apply _root_.norm_penalty_eq_nonnegative_linear_penalty_comp_norm <;> assumption

#print axioms recovered_2
section

variable [InnerProductSpace ℝ E]


private theorem recovered_3 (lam : ℝ) :
    LowerSemicontinuous (nonnegative_linear_penalty lam) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19.0.lowerSemicontinuous_nonnegative_linear_penalty")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19.0.lowerSemicontinuous_nonnegative_linear_penalty") (lam := lam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19.0.lowerSemicontinuous_nonnegative_linear_penalty") <;> assumption

#print axioms recovered_3

private theorem recovered_4 :
    is_convex_function (extendedIndicator (Set.Ici (0 : ℝ))) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19.0.isConvexFunction_extendedIndicator_Ici")
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19.0.isConvexFunction_extendedIndicator_Ici") <;> assumption

#print axioms recovered_4

private theorem recovered_5 (lam : ℝ) :
    is_convex_function (nonnegative_linear_penalty lam) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19.0.isConvex_nonnegative_linear_penalty")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19.0.isConvex_nonnegative_linear_penalty") (lam := lam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_19.0.isConvex_nonnegative_linear_penalty") <;> assumption

#print axioms recovered_5

theorem recovered_6
    (lam : ℝ) (hlam : 0 < lam) (x : E) :
    prox[norm_penalty lam] x = {(1 - lam / max ‖x‖ lam) • x} := by
  first
  | exact _root_.prox_norm_penalty_eq_singleton_shrinkage
  | exact _root_.prox_norm_penalty_eq_singleton_shrinkage (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_norm_penalty_eq_singleton_shrinkage <;> assumption

#print axioms recovered_6

@[simp] theorem recovered_7
    (lam : ℝ) (hlam : 0 < lam) {x u : E} :
    u ∈ prox[norm_penalty lam] x ↔ u = (1 - lam / max ‖x‖ lam) • x := by
  first
  | exact _root_.mem_prox_norm_penalty_iff
  | exact _root_.mem_prox_norm_penalty_iff (lam := lam) (hlam := hlam) (x := x) (u := u)
  | solve | apply _root_.mem_prox_norm_penalty_iff <;> assumption

#print axioms recovered_7

theorem recovered_8
    (lam : ℝ) (hlam : 0 < lam) (x : E) (hx : ‖x‖ ≤ lam) :
    prox[norm_penalty lam] x = {(0 : E)} := by
  first
  | exact _root_.prox_norm_penalty_eq_singleton_zero_of_norm_le
  | exact _root_.prox_norm_penalty_eq_singleton_zero_of_norm_le (lam := lam) (hlam := hlam) (x := x) (hx := hx)
  | solve | apply _root_.prox_norm_penalty_eq_singleton_zero_of_norm_le <;> assumption

#print axioms recovered_8

theorem recovered_9
    (lam : ℝ) (hlam : 0 < lam) (x : E) (hx : lam < ‖x‖) :
    prox[norm_penalty lam] x = {(1 - lam / ‖x‖) • x} := by
  first
  | exact _root_.prox_norm_penalty_eq_singleton_shrinkage_of_lt_norm
  | exact _root_.prox_norm_penalty_eq_singleton_shrinkage_of_lt_norm (lam := lam) (hlam := hlam) (x := x) (hx := hx)
  | solve | apply _root_.prox_norm_penalty_eq_singleton_shrinkage_of_lt_norm <;> assumption

#print axioms recovered_9
end

end



end Recovery_F_757c96eb69ec1191bd05e844
