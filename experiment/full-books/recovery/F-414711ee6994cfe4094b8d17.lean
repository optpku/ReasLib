import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_414711ee6994cfe4094b8d17

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

attribute [local instance] Classical.propDecidable

/- Example 6.20 is `source-facing`: the textbook object is the cubic norm penalty
`x ↦ λ ‖x‖^3`, stated on the chapter owner `prox[...]` from Definition 6.1. Domain sampling
against Definition 6.1, Lemma 6.5 (3), Theorem 6.18, and Example 6.19 shows the owner split
here:

- `source-facing`: the vector penalty `cubic_norm_penalty`,
- `core/canonical`: the chapter radial proximal owner `prox_norm_composition_eq_piecewise`,
- `bridge/view`: the existing scalar positive-ray owner `nonnegative_cubic_penalty`.

The primitive data are only `lam` and the norm-based penalty itself; the scalar cubic profile is
already owned canonically by `nonnegative_cubic_penalty`, so no parallel wrapper should remain in
this file. -/
-- Semantic recall: `lean_leansearch` produced no direct useful hit for this radial cubic proximal
-- formula, so the owner/API choice is verified from the local Chapter 6 precedent and
-- `prox_norm_composition_eq_piecewise`.

/-  The cubic norm penalty `x ↦ λ ‖x‖^3`. -/

def recovered_0 (lam : ℝ) : E → EReal :=
  fun x ↦ ((lam * ‖x‖ ^ (3 : ℕ) : ℝ) : EReal)

/-  Evaluating the cubic norm penalty gives the value `λ ‖x‖^3`. -/

example : @recovered_0 = @_root_.cubic_norm_penalty := rfl
#print axioms recovered_0

@[simp] theorem recovered_1 (lam : ℝ) (x : E) :
    cubic_norm_penalty lam x = ((lam * ‖x‖ ^ (3 : ℕ) : ℝ) : EReal) := by
  first
  | exact _root_.cubic_norm_penalty_apply
  | exact _root_.cubic_norm_penalty_apply (lam := lam) (x := x)
  | solve | apply _root_.cubic_norm_penalty_apply <;> assumption

#print axioms recovered_1

theorem recovered_2 (lam : ℝ) :
    cubic_norm_penalty lam = nonnegative_cubic_penalty lam ∘ fun x : E ↦ ‖x‖ := by
  first
  | exact _root_.cubic_norm_penalty_eq_nonnegative_cubic_penalty_comp_norm
  | exact _root_.cubic_norm_penalty_eq_nonnegative_cubic_penalty_comp_norm (lam := lam)
  | solve | apply _root_.cubic_norm_penalty_eq_nonnegative_cubic_penalty_comp_norm <;> assumption

#print axioms recovered_2
section ProximalFormula

variable [InnerProductSpace ℝ E]

/-  Helper for Example 6.20: the effective domain of `nonnegative_cubic_penalty lam` is exactly
the nonnegative ray. -/

private theorem recovered_3 (lam t : ℝ) :
    t ∈ effective_domain (nonnegative_cubic_penalty lam) ↔ 0 ≤ t := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.mem_effective_domain_nonnegative_cubic_penalty_iff")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.mem_effective_domain_nonnegative_cubic_penalty_iff") (lam := lam) (t := t)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.mem_effective_domain_nonnegative_cubic_penalty_iff") <;> assumption

#print axioms recovered_3

private theorem recovered_4 (lam : ℝ) :
    LowerSemicontinuous (nonnegative_cubic_penalty lam) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.lowerSemicontinuous_nonnegative_cubic_penalty")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.lowerSemicontinuous_nonnegative_cubic_penalty") (lam := lam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.lowerSemicontinuous_nonnegative_cubic_penalty") <;> assumption

#print axioms recovered_4

private theorem recovered_5 (lam : ℝ) (hlam : 0 ≤ lam) :
    is_convex_function (nonnegative_cubic_penalty lam) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.isConvex_nonnegative_cubic_penalty")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.isConvex_nonnegative_cubic_penalty") (lam := lam) (hlam := hlam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.isConvex_nonnegative_cubic_penalty") <;> assumption

#print axioms recovered_5

private theorem recovered_6 (lam : ℝ) (hlam : 0 < lam) :
    prox[nonnegative_cubic_penalty lam] 0 = {0} := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.prox_nonnegative_cubic_penalty_at_zero")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.prox_nonnegative_cubic_penalty_at_zero") (lam := lam) (hlam := hlam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap06.Example_6_20.0.prox_nonnegative_cubic_penalty_at_zero") <;> assumption

#print axioms recovered_6

theorem recovered_7 (lam : ℝ) (hlam : 0 < lam) (x : E) :
    prox[cubic_norm_penalty lam] x =
      if x = 0 then
        {u : E | ‖u‖ ∈ prox[nonnegative_cubic_penalty lam] 0}
      else
        (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[nonnegative_cubic_penalty lam] ‖x‖ := by
  first
  | exact _root_.prox_cubic_norm_penalty_eq_piecewise
  | exact _root_.prox_cubic_norm_penalty_eq_piecewise (lam := lam) (hlam := hlam) (x := x)
  | solve | apply _root_.prox_cubic_norm_penalty_eq_piecewise <;> assumption

#print axioms recovered_7

@[simp] theorem recovered_8 (lam : ℝ) (hlam : 0 < lam) :
    prox[cubic_norm_penalty lam] (0 : E) =
      {u : E | ‖u‖ ∈ prox[nonnegative_cubic_penalty lam] 0} := by
  first
  | exact _root_.prox_cubic_norm_penalty_at_zero
  | exact _root_.prox_cubic_norm_penalty_at_zero (lam := lam) (hlam := hlam)
  | solve | apply _root_.prox_cubic_norm_penalty_at_zero <;> assumption

#print axioms recovered_8

@[simp] theorem recovered_9
    (lam : ℝ) (hlam : 0 < lam) {u : E} :
    u ∈ prox[cubic_norm_penalty lam] (0 : E) ↔ ‖u‖ ∈ prox[nonnegative_cubic_penalty lam] 0 := by
  first
  | exact _root_.mem_prox_cubic_norm_penalty_at_zero_iff
  | exact _root_.mem_prox_cubic_norm_penalty_at_zero_iff (lam := lam) (hlam := hlam) (u := u)
  | solve | apply _root_.mem_prox_cubic_norm_penalty_at_zero_iff <;> assumption

#print axioms recovered_9

theorem recovered_10
    (lam : ℝ) (hlam : 0 < lam) {x : E} (hx : x ≠ 0) :
    prox[cubic_norm_penalty lam] x =
      (fun t : ℝ ↦ (t / ‖x‖) • x) '' prox[nonnegative_cubic_penalty lam] ‖x‖ := by
  first
  | exact _root_.prox_cubic_norm_penalty_of_ne_zero
  | exact _root_.prox_cubic_norm_penalty_of_ne_zero (lam := lam) (hlam := hlam) (x := x) (hx := hx)
  | solve | apply _root_.prox_cubic_norm_penalty_of_ne_zero <;> assumption

#print axioms recovered_10

theorem recovered_11
    (lam : ℝ) (hlam : 0 < lam) {x u : E} (hx : x ≠ 0) :
    u ∈ prox[cubic_norm_penalty lam] x ↔
      ∃ t : ℝ, t ∈ prox[nonnegative_cubic_penalty lam] ‖x‖ ∧ (t / ‖x‖) • x = u := by
  first
  | exact _root_.mem_prox_cubic_norm_penalty_of_ne_zero_iff
  | exact _root_.mem_prox_cubic_norm_penalty_of_ne_zero_iff (lam := lam) (hlam := hlam) (x := x) (u := u) (hx := hx)
  | solve | apply _root_.mem_prox_cubic_norm_penalty_of_ne_zero_iff <;> assumption

#print axioms recovered_11
end ProximalFormula

end


end


end Recovery_F_414711ee6994cfe4094b8d17
