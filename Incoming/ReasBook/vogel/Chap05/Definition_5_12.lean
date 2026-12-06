/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.Circulant

/-!
# Circulant matrices

The checks describe the circulant matrix on `Fin n`, its entry formula, and the
recovery of its generating vector from the first column in nonzero dimension.
-/

universe u

/- vogel | Chap05.Definition_5_12 | ComputationalMethodsInverseProblems_Vogel_2002.Chap05.Definition_5_12
Definition 5.12. Circulant `n × n` matrices are represented by the canonical
mathlib owner `Matrix.circulant`; `Matrix.circulant_apply` gives the displayed
entrywise formula, and `Matrix.circulant_col_zero_eq` states that the generating
vector is the first column entrywise. -/
#check (_root_.Matrix.circulant :
  ∀ {α : Type u} {n : ℕ}, (Fin n → α) → Matrix (Fin n) (Fin n) α)

#check (_root_.Matrix.circulant_apply :
  ∀ {α : Type u} {n : ℕ} (c : Fin n → α) (i j : Fin n),
    Matrix.circulant c i j = c (i - j))

#check (_root_.Matrix.circulant_col_zero_eq :
  ∀ {α : Type u} {n : ℕ} [NeZero n] (c : Fin n → α) (i : Fin n),
    Matrix.circulant c i 0 = c i)

#check (_root_.Matrix.circulant_col_zero :
  ∀ {α : Type u} {n : ℕ} [NeZero n] (c : Fin n → α),
    (Matrix.circulant c).col 0 = c)
