/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring

/-!
# Hensel lifting along powers of a polynomial

Let `P` be an irreducible polynomial over a field with nonzero derivative. If
`U` is congruent to `X` modulo `P` and `P.comp U` is divisible by `P ^ (n + 1)`,
a correction of the form `S * P ^ (n + 1)` makes the new composition divisible
by `P ^ (n + 2)`. Invertibility of the derivative modulo `P` gives the
correction through a first-order Taylor expansion.

Starting from `X` and iterating this construction gives polynomial
approximations to a root of `P` modulo every positive power of `P`.
-/

@[expose] public section

noncomputable section

namespace Polynomial

open scoped BigOperators

variable {𝕜 : Type*} [Field 𝕜]

/--
Given `U ≡ X (mod P)`, choose `S` so that `Rn + (P' ∘ U) * S ≡ 0 (mod P)`.

The class of `P'` is invertible in the field `𝕜[X]/(P)`. A Bézout coefficient for `P'`
gives a polynomial representative of its inverse.
-/
private lemma exists_dvd_add_derivative_comp_mul
    (P U Rn : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0) (hUX : P ∣ (U - X)) :
    ∃ S : Polynomial 𝕜, P ∣ (Rn + (P.derivative.comp U) * S) := by
  have hsep := (separable_iff_derivative_ne_zero hP).2 hP'
  obtain ⟨a, b, hab⟩ := (separable_def' P).1 hsep
  have hdiff : U - X ∣ P.derivative.comp U - P.derivative := by
    have h := sub_dvd_eval_sub U X (P.derivative.map C)
    rw [eval_map, eval_map] at h
    change U - X ∣ P.derivative.comp U - P.derivative.comp X at h
    simpa only [comp_X] using h
  obtain ⟨A, hA⟩ := hUX.trans hdiff
  refine ⟨-(Rn * b), Rn * a - Rn * b * A, ?_⟩
  calc
    Rn + P.derivative.comp U * -(Rn * b) =
        Rn * (a * P + b * P.derivative) - Rn * b * P.derivative.comp U := by
          rw [hab, mul_one]
          ring
    _ = Rn * (a * P) - Rn * b * (P.derivative.comp U - P.derivative) := by ring
    _ = P * (Rn * a - Rn * b * A) := by rw [hA]; ring

/--
One Hensel-style lifting step: if `P.comp U` is divisible by `P^(n+1)` and `U ≡ X (mod P)`, then
we can adjust `U` by `S * P^(n+1)` so that `P.comp` becomes divisible by `P^(n+2)`.
-/
lemma exists_comp_add_mul_pow_succ
    (P U Rn : Polynomial 𝕜) (n : ℕ) (hP : Irreducible P) (hP' : P.derivative ≠ 0)
    (hUX : P ∣ (U - X)) (hcomp : P.comp U = Rn * P ^ (n + 1)) :
    ∃ (S Rn1 : Polynomial 𝕜), P.comp (U + S * P ^ (n + 1)) = Rn1 * P ^ (n + 2) := by
  obtain ⟨S, A, hA⟩ := exists_dvd_add_derivative_comp_mul P U Rn hP hP' hUX
  obtain ⟨T, hT⟩ := exists_comp_add_eq_taylor P U (S * P ^ (n + 1))
  refine ⟨S, A + T * S ^ 2 * P ^ n, ?_⟩
  calc
    P.comp (U + S * P ^ (n + 1)) =
        (Rn + P.derivative.comp U * S) * P ^ (n + 1) +
          T * S ^ 2 * (P ^ (n + 1) * P ^ (n + 1)) := by
            rw [hT, hcomp]
            ring
    _ = (A + T * S ^ 2 * P ^ n) * P ^ (n + 2) := by
      rw [hA, ← pow_add, show n + 1 + (n + 1) = n + (n + 2) by omega, pow_add,
        show P ^ (n + 2) = P ^ (n + 1) * P by rw [pow_succ]]
      ring

/-- A polynomial lift at stage `n`, with center `U` congruent to `X` modulo `P`, quotient `R` of
`P.comp U` by `P ^ (n + 1)`, and latest correction coefficient `q`. -/
structure PowerLiftState (P : Polynomial 𝕜) (n : ℕ) where
  U : Polynomial 𝕜
  R : Polynomial 𝕜
  q : Polynomial 𝕜
  hcomp : P.comp U = R * P ^ (n + 1)
  hmod : P ∣ U - X

/-- The initial lift state has center `X`, quotient `1`, and correction coefficient `0`. -/
def PowerLiftState.base (P : Polynomial 𝕜) : PowerLiftState P 0 where
  U := X
  R := 1
  q := 0
  hcomp := by simp
  hmod := by simp

/-- Advance a lift state using a correction coefficient `S` and a quotient `R'` for the
corrected composition. The new center is `U + S * P ^ (n + 1)` and remains congruent to `X`. -/
def PowerLiftState.advance {P : Polynomial 𝕜} {n : ℕ} (st : PowerLiftState P n)
    (S R' : Polynomial 𝕜) (h : P.comp (st.U + S * P ^ (n + 1)) = R' * P ^ (n + 2)) :
    PowerLiftState P (n + 1) where
  U := st.U + S * P ^ (n + 1)
  R := R'
  q := S
  hcomp := h
  hmod := by
    rw [add_comm st.U, add_sub_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self P (Nat.succ_ne_zero n)) S) st.hmod

/--
Let `𝕜` be a field and `P` be an irreducible polynomial over `𝕜`. If `P' ≠ 0`, then there exists
an infinite sequence of pairs of polynomials `(Q₀, R₀), (Q₁, R₁), …` such that for all `k ≥ 0`,
`P(X + ∑_{i=1}^k Qᵢ(X) * P(X)^i) = Rₖ(X) * P(X)^(k+1)`.
-/
lemma exists_comp_X_add_sum_mul_pow_eq_mul_pow
    (P : Polynomial 𝕜) (hP : Irreducible P) (hP' : P.derivative ≠ 0) :
    ∃ (Q R : ℕ → Polynomial 𝕜),
      ∀ k : ℕ,
        P.comp
            (Polynomial.X +
              Finset.sum (Finset.range k) (fun i => Q (i + 1) * P ^ (i + 1))) =
          R k * P ^ (k + 1) := by
  classical
  let step (n : ℕ) (st : PowerLiftState P n) : PowerLiftState P (n + 1) :=
    let h := exists_comp_add_mul_pow_succ P st.U st.R n hP hP' st.hmod st.hcomp
    st.advance h.choose h.choose_spec.choose h.choose_spec.choose_spec
  let state : (n : ℕ) → PowerLiftState P n := Nat.rec (PowerLiftState.base P) step
  refine ⟨fun n => (state n).q, fun n => (state n).R, ?_⟩
  have hU (k : ℕ) :
      (state k).U = X + ∑ i ∈ Finset.range k, (state (i + 1)).q * P ^ (i + 1) := by
    induction k with
    | zero => simp [state, PowerLiftState.base]
    | succ k ih =>
      have hstep :
          (state (k + 1)).U = (state k).U + (state (k + 1)).q * P ^ (k + 1) := rfl
      rw [hstep, ih, Finset.sum_range_succ, add_assoc]
  intro k
  rw [← hU]
  exact (state k).hcomp

end Polynomial
