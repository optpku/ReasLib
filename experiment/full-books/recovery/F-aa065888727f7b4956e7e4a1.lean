import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_aa065888727f7b4956e7e4a1

open Lean Elab Term in
elab "recoveryPrivate% " key:str : term => do
  let env ← getEnv
  let requested := key.getString
  let some (name, _) := env.constants.toList.find? (fun (name, _) => name.toString == requested)
    | throwError "Private proof was not found"
  Lean.Meta.mkConstWithFreshMVarLevels name





-- Declarations for this item will be appended below by the statement pipeline.

open WithLp (toLp)
open scoped RealInnerProductSpace

noncomputable section

section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/- Proposition 12.10 is `source-facing`: it gives the closed proximal formula for the
two-coordinate penalty `(u, v) ↦ λ |u - v|` on the chapter's canonical Euclidean `ℝ²` owner
`EuclideanSpace ℝ (Fin 2)`.

Domain sampling against Definition 6.1, Definition 6.2, Lemma 6.5, and Example 6.17 identifies:

- `source-facing`: the penalty `pair_difference_penalty λ` and its explicit proximal point;
- `core/canonical`: `prox[...]`, `absolute_value_penalty`, `innerSL`, and `𝒯[·]`;
- `bridge/view`: the identification of `pair_difference_penalty λ` with the rank-one penalty
  `absolute_value_penalty 1 ∘ innerSL ℝ (toLp 2 ![λ, -λ])` when `λ ≥ 0`.

The public API therefore keeps the concrete two-coordinate penalty and the explicit proximal
point, while the proof reuses the Chapter 6 rank-one owner instead of introducing a parallel
local wheel. -/

/-  The Euclidean two-coordinate penalty `(u, v) ↦ λ |u - v|`. -/

def recovered_0 (lam : ℝ) : E2 → EReal :=
  fun x ↦ ((lam * |x 0 - x 1| : ℝ) : EReal)

/-  For `λ ≥ 0`, the two-coordinate penalty is the rank-one absolute-value penalty attached to the
vector `(λ, -λ)`. -/

example : @recovered_0 = @_root_.pair_difference_penalty := rfl
#print axioms recovered_0

theorem recovered_1 (lam : ℝ) (hlam : 0 ≤ lam) :
    pair_difference_penalty lam =
      absolute_value_penalty 1 ∘ innerSL ℝ (toLp 2 ![lam, -lam]) := by
  first
  | exact _root_.pair_difference_penalty_eq_abs_inner
  | exact _root_.pair_difference_penalty_eq_abs_inner (lam := lam) (hlam := hlam)
  | solve | apply _root_.pair_difference_penalty_eq_abs_inner <;> assumption

#print axioms recovered_1

def recovered_2 (lam y z : ℝ) : ℝ :=
  (((|y - z| - 2 * lam)⁺ * Real.sign (y - z) - (y - z)) / 2)

/-  The explicit proximal point from Proposition 12.10. -/

example : @recovered_2 = @_root_.pair_difference_prox_correction := rfl
#print axioms recovered_2

def recovered_3 (lam y z : ℝ) : E2 :=
  toLp 2
    ![
      y + pair_difference_prox_correction lam y z,
      z - pair_difference_prox_correction lam y z
    ]


example : @recovered_3 = @_root_.pair_difference_prox_point := rfl
#print axioms recovered_3

private lemma recovered_4 (lam t : ℝ) (hlam : 0 ≤ lam) :
    (lam * t)⁺ = lam * t⁺ := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_posPart_scale")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_posPart_scale") (lam := lam) (t := t) (hlam := hlam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_posPart_scale") <;> assumption

#print axioms recovered_4

private lemma recovered_5 (lam y z : ℝ) (hlam : 0 < lam) :
    Real.sign (lam * y - lam * z) = Real.sign (y - z) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_sign_scale")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_sign_scale") (lam := lam) (y := y) (z := z) (hlam := hlam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_sign_scale") <;> assumption

#print axioms recovered_5

private lemma recovered_6 (r : ℝ) :
    Real.sign r = (((SignType.sign r : SignType) : ℝ)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_real_sign_eq_signType")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_real_sign_eq_signType") (r := r)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_real_sign_eq_signType") <;> assumption

#print axioms recovered_6

private lemma recovered_7 (lam y z : ℝ) (hlam : 0 < lam) :
    (|lam * y - lam * z| - 2 * lam ^ 2)⁺ *
        (((SignType.sign (lam * y - lam * z) : SignType) : ℝ)) -
        (lam * y - lam * z) =
      lam * (((|y - z| - 2 * lam)⁺ * (((SignType.sign (y - z) : SignType) : ℝ))) - (y - z)) := by
  first
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_scaled_numerator")
  | exact (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_scaled_numerator") (lam := lam) (y := y) (z := z) (hlam := hlam)
  | solve | apply (recoveryPrivate% "_private.Books.FirstOrderMethodsOptimization_Beck_2017.Chap12.Proposition_12_10.0.pair_difference_scaled_numerator") <;> assumption

#print axioms recovered_7

theorem recovered_8
    (lam y z : ℝ) (hlam : 0 < lam) :
    prox[pair_difference_penalty lam] (toLp 2 ![y, z]) =
      {(toLp 2 ![y, z]) +
        (((𝒯[2 * lam ^ 2] (lam * y - lam * z) - (lam * y - lam * z)) / (2 * lam ^ 2)) •
          (toLp 2 ![lam, -lam]))} := by
  first
  | exact _root_.prox_pair_difference_penalty_eq_singleton_soft_thresholding
  | exact _root_.prox_pair_difference_penalty_eq_singleton_soft_thresholding (lam := lam) (y := y) (z := z) (hlam := hlam)
  | solve | apply _root_.prox_pair_difference_penalty_eq_singleton_soft_thresholding <;> assumption

#print axioms recovered_8

theorem recovered_9
    (lam : ℝ) (hlam : 0 ≤ lam) (y z : ℝ) :
    prox[pair_difference_penalty lam] (toLp 2 ![y, z]) =
      {pair_difference_prox_point lam y z} := by
  first
  | exact _root_.prox_pair_difference_penalty_eq_singleton
  | exact _root_.prox_pair_difference_penalty_eq_singleton (lam := lam) (hlam := hlam) (y := y) (z := z)
  | solve | apply _root_.prox_pair_difference_penalty_eq_singleton <;> assumption

#print axioms recovered_9
end


end


end Recovery_F_aa065888727f7b4956e7e4a1
