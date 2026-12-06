/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Algebra.Ring.Periodic
public import ReasLib.Data.Fin.Periodic

/-!
# Periodic extension of a finite vector

Vogel's Definition 5.4 specifies periodic extension to the integers by its period and its
agreement on the base window. Equation (5.21) characterizes periodicity by integer congruence.
-/

universe u

/- Equation (5.21). An integer-indexed sequence is `n`-periodic exactly when its values
agree at integer indices that are congruent modulo `n`. -/
#check (@_root_.Function.periodic_iff_int_modEq :
  ∀ {α : Type u} {n : ℕ} {t : ℤ → α},
    Function.Periodic t (n : ℤ) ↔ ∀ i j, i ≡ j [ZMOD n] → t i = t j)

/- vogel | Chap05.Definition_5_4 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_4
Definition 5.4. For `0 < n`, the periodic extension of `t : Fin n → α` is `n`-periodic
and agrees with `t` on the base window `0, ..., n - 1`. -/
#check (@_root_.Function.periodicExtension_spec :
  ∀ {α : Type u} {n : ℕ} (h : 0 < n) (t : Fin n → α),
    Function.Periodic (Function.periodicExtension h t) (n : ℤ) ∧
      ∀ i : Fin n, Function.periodicExtension h t ((i : ℕ) : ℤ) = t i)

/- The `[NeZero n]` periodic extension of `t : Fin n → α` is `n`-periodic and agrees with `t`
on the base window `0, ..., n - 1`. -/
#check (@_root_.Function.periodicExtensionOfNeZero_spec :
  ∀ {α : Type u} {n : ℕ} [NeZero n] (t : Fin n → α),
    Function.Periodic (Function.periodicExtensionOfNeZero t) (n : ℤ) ∧
      ∀ i : Fin n, Function.periodicExtensionOfNeZero t ((i : ℕ) : ℤ) = t i)
