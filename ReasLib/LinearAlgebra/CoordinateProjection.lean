/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Coordinate projections on real vectors

The prefix projection restricts a vector indexed by `Fin n` to its first
`m` coordinates when `m ≤ n`. For vectors with two consecutive blocks,
the prefix and suffix projections recover the respective blocks of a
vector built with `Fin.append`.
-/

@[expose] public section

/-- The coordinate projection onto the first `m` components as a real linear map. -/
def projectionLinearMap {n m : Nat} (hmn : m ≤ n) :
    (Fin n → Real) →ₗ[Real] (Fin m → Real) :=
  LinearMap.funLeft ℝ ℝ (Fin.castLE hmn)

/-- Two vectors satisfy the prefix projection equation exactly when their first `m`
coordinates agree. -/
lemma projectionLinearMap_eq_iff {n m : Nat} (hmn : m ≤ n)
    (x : Fin n → Real) (y : Fin m → Real) :
    projectionLinearMap hmn x = y ↔
      ∀ i : Fin m, x ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = y i := by
  exact funext_iff

/-- The linear projection onto the first `n` coordinates of a vector of length `n + m`. -/
def projXLinearMap {n m : Nat} : (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Fin.castAdd m)

/-- The linear projection onto the last `m` coordinates of a vector of length `n + m`. -/
def projLamLinearMap {n m : Nat} : (Fin (n + m) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Fin.natAdd n)

/-- The prefix projection evaluates a vector at the corresponding index in its first block. -/
@[simp] theorem projXLinearMap_apply {n m : Nat} (z : Fin (n + m) → ℝ) (i : Fin n) :
    projXLinearMap z i = z (Fin.castAdd m i) :=
  rfl

/-- The suffix projection evaluates a vector at the corresponding index in its second block. -/
@[simp] theorem projLamLinearMap_apply {n m : Nat} (z : Fin (n + m) → ℝ) (i : Fin m) :
    projLamLinearMap z i = z (Fin.natAdd n i) :=
  rfl

/-- The prefix projection recovers the first vector of a concatenation. -/
@[simp] theorem projXLinearMap_append {n m : Nat} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    projXLinearMap (Fin.append x y) = x :=
  funext (Fin.append_left x y)

/-- The suffix projection recovers the second vector of a concatenation. -/
@[simp] theorem projLamLinearMap_append {n m : Nat} (x : Fin n → ℝ) (y : Fin m → ℝ) :
    projLamLinearMap (Fin.append x y) = y :=
  funext (Fin.append_right x y)
