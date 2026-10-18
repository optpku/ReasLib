import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_11
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_58692e07ae407a9b567e763b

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

open InnerProductSpace (toDualMap)
open Matrix

section

variable {E : Type u} {m : ℕ}

/- Proposition 8.11 is `source-facing` in the Chapter 8 dual projected-subgradient API. Domain
sampling against the existing project owners shows that the canonical subgradient surface is
Chapter 3's `strongDualSubdifferential`; the genuinely new object here is only the dual function
`q`. Since the textbook writes the subgradient as the multiplier-space vector `-g(x_λ)`, the main
statement uses the canonical Riesz bridge `toDualMap` rather than introducing a second local
subgradient owner. -/
recall strongDualSubdifferential

local notation "Λ" => EuclideanSpace ℝ (Fin m)

/-  The Chapter 8 dual function `q` attached to the inequality-constrained problem data `X`, `f`,
and `g`. On the nonnegative orthant it is the infimum of the Lagrangian
`x ↦ f x + λᵀ g(x)` over `X`; outside the orthant it is set to `⊥` so that `-q` has effective
domain exactly the multiplier region `λ ≥ 0`. -/

def recovered_0 (X : Set E) (f : E → ℝ) (g : E → Λ) (lam : Λ) : EReal :=
  if _ : ∀ i : Fin m, 0 ≤ lam i then
    sInf ((fun x : E ↦ ((f x + dotProduct lam (g x) : ℝ) : EReal)) '' X)
  else
    ⊥

-- Proof sketch: unfold `dualFunction`; under coordinatewise nonnegativity of `λ`, the defining
-- `if` reduces to the Lagrangian-infimum branch.
/-  On the nonnegative orthant, `dualFunction X f g λ` is exactly the infimum over `X` of the
Lagrangian values `f x + λᵀ g(x)`. -/

example : @recovered_0 = @_root_.dualFunction := rfl
#print axioms recovered_0

theorem recovered_1
    (X : Set E) (f : E → ℝ) (g : E → Λ) (lam : Λ)
    (hlam : ∀ i : Fin m, 0 ≤ lam i) :
    dualFunction X f g lam =
      sInf ((fun x : E ↦ ((f x + dotProduct lam (g x) : ℝ) : EReal)) '' X) := by
  first
  | exact _root_.dualFunction_eq_sInf_of_nonneg
  | exact _root_.dualFunction_eq_sInf_of_nonneg (X := X) (f := f) (g := g) (lam := lam) (hlam := hlam)
  | solve | apply _root_.dualFunction_eq_sInf_of_nonneg <;> assumption

#print axioms recovered_1

@[simp] theorem recovered_2
    (X : Set E) (f : E → ℝ) (g : E → Λ) (lam : Λ)
    (hlam : ¬ ∀ i : Fin m, 0 ≤ lam i) :
    dualFunction X f g lam = ⊥ := by
  first
  | exact _root_.dualFunction_eq_bot_of_not_nonneg
  | exact _root_.dualFunction_eq_bot_of_not_nonneg (X := X) (f := f) (g := g) (lam := lam) (hlam := hlam)
  | solve | apply _root_.dualFunction_eq_bot_of_not_nonneg <;> assumption

#print axioms recovered_2

lemma recovered_3
    (X : Set E) (f : E → ℝ) (g : E → Λ) (mu : Λ)
    (hmu : mu ∈ effective_domain (fun ν ↦ -dualFunction X f g ν)) :
    ∀ i : Fin m, 0 ≤ mu i := by
  first
  | exact _root_.mem_effective_domain_neg_dualFunction_imp_nonneg
  | exact _root_.mem_effective_domain_neg_dualFunction_imp_nonneg (X := X) (f := f) (g := g) (mu := mu) (hmu := hmu)
  | solve | apply _root_.mem_effective_domain_neg_dualFunction_imp_nonneg <;> assumption

#print axioms recovered_3

lemma recovered_4
    (X : Set E) (f : E → ℝ) (g : E → Λ) (mu : Λ) {x : E}
    (hx : x ∈ X) (hmu : ∀ i : Fin m, 0 ≤ mu i) :
    dualFunction X f g mu ≤ ((f x + dotProduct mu (g x) : ℝ) : EReal) := by
  first
  | exact _root_.dualFunction_le_lagrangian_value_of_nonneg
  | exact _root_.dualFunction_le_lagrangian_value_of_nonneg (X := X) (f := f) (g := g) (mu := mu) (x := x) (hx := hx) (hmu := hmu)
  | solve | apply _root_.dualFunction_le_lagrangian_value_of_nonneg <;> assumption

#print axioms recovered_4

private lemma recovered_5
    (u v : Λ) :
    ((toDualMap ℝ Λ v) u : ℝ) = dotProduct u v := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_11.0.toDualMap_apply_eq_dotProduct")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_11.0.toDualMap_apply_eq_dotProduct") (u := u) (v := v)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_11.0.toDualMap_apply_eq_dotProduct") <;> assumption

#print axioms recovered_5

theorem recovered_6
    (X : Set E) (f : E → ℝ) (g : E → Λ) (lam : Λ) (xLambda : E)
    (hxLambda : xLambda ∈ X)
    (hattained :
      dualFunction X f g lam =
        ((f xLambda + dotProduct lam (g xLambda) : ℝ) : EReal)) :
    toDualMap ℝ Λ (-(g xLambda)) ∈
      strongDualSubdifferential (fun μ ↦ -dualFunction X f g μ) lam := by
  first
  | exact _root_.mem_strongDualSubdifferential_neg_dualFunction
  | exact _root_.mem_strongDualSubdifferential_neg_dualFunction (X := X) (f := f) (g := g) (lam := lam) (xLambda := xLambda) (hxLambda := hxLambda) (hattained := hattained)
  | solve | apply _root_.mem_strongDualSubdifferential_neg_dualFunction <;> assumption

#print axioms recovered_6
end


end


end Recovery_F_58692e07ae407a9b567e763b
