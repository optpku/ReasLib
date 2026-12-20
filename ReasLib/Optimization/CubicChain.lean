/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Embedding
import Lean.Elab.Tactic.Omega

/-!
# Cubic chain objective

For a prefix of length `k`, the objective combines absolute cubes of adjacent
differences and of the final prefix coordinate, a negative linear term in the
first coordinate, and a separable absolute-cube sum on the tail. When `k = 0`,
the objective is one third of the absolute-cube sum over all coordinates.
The evaluation lemma exposes these formulas in the original coordinate space.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004),
  Section 4.3.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

variable {n k : ℕ}

-- Preserve private index and coordinate helpers while exposing the objective equations.
set_option backward.privateInPublic true in
private theorem fk_prefix_len_le (hk : 0 < k) (hkn : k ≤ n) : (k - 1) + 1 ≤ n := by
  omega

set_option backward.privateInPublic true in
private def fkPrefixEmb (hk : 0 < k) (hkn : k ≤ n) : Fin ((k - 1) + 1) ↪ Fin n :=
  Fin.castLEEmb (fk_prefix_len_le hk hkn)

set_option backward.privateInPublic true in
private def fkTailEmb : Fin (n - k) ↪ Fin n :=
  Fin.natAdd_castLEEmb (Nat.sub_le n k)

set_option backward.privateInPublic true in
private def fkPrefixCoords (hk : 0 < k) (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) : Fin ((k - 1) + 1) → ℝ :=
  x ∘ fkPrefixEmb hk hkn

set_option backward.privateInPublic true in
private def fkTailCoords (x : EuclideanSpace ℝ (Fin n)) : Fin (n - k) → ℝ :=
  x ∘ fkTailEmb

-- The exposed objective retains its private coordinate maps and their defining equations.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- For `k ≤ n`, the cubic chain objective on `ℝⁿ` is one third of the sum of
absolute cubes of adjacent differences among the first `k` coordinates and the last active
coordinate, minus the first coordinate, plus one third of the inactive-coordinate absolute
cubes. When `k = 0`, it is one third of the sum of all coordinate absolute cubes. -/
def fk (hkn : k ≤ n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦
    if hk : 0 < k then
      (1 / 3 : ℝ) *
          ((∑ i : Fin (k - 1),
              |fkPrefixCoords hk hkn x (Fin.castSucc i) - fkPrefixCoords hk hkn x i.succ| ^
                  (3 : ℕ)) +
            |fkPrefixCoords hk hkn x (Fin.last (k - 1))| ^ (3 : ℕ)) -
        fkPrefixCoords hk hkn x 0 +
        (1 / 3 : ℝ) * ∑ i : Fin (n - k), |fkTailCoords x i| ^ (3 : ℕ)
    else
      (1 / 3 : ℝ) * ∑ i : Fin n, |x i| ^ (3 : ℕ)

-- The coordinate formula retains the private proof of the prefix index bound.
set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- Evaluating the cubic chain objective gives its adjacent-difference, terminal-coordinate,
linear, and inactive-tail formula, with the full absolute-cube sum when `k = 0`. -/
@[simp]
theorem fk_apply (hkn : k ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    fk hkn x =
      if hk : 0 < k then
        (1 / 3 : ℝ) *
            ((∑ i : Fin (k - 1),
                |x (Fin.castLE (fk_prefix_len_le hk hkn) (Fin.castSucc i)) -
                    x (Fin.castLE (fk_prefix_len_le hk hkn) i.succ)| ^ (3 : ℕ)) +
              |x (Fin.castLE (fk_prefix_len_le hk hkn) (Fin.last (k - 1)))| ^ (3 : ℕ)) -
          x (Fin.castLE (fk_prefix_len_le hk hkn) 0) +
          (1 / 3 : ℝ) *
            ∑ i : Fin (n - k),
              |x (Fin.natAdd_castLEEmb (Nat.sub_le n k) i)| ^ (3 : ℕ)
      else
        (1 / 3 : ℝ) * ∑ i : Fin n, |x i| ^ (3 : ℕ) := by
  by_cases hk : 0 < k
  · simp [fk, hk, fkPrefixCoords, fkPrefixEmb, fkTailCoords, fkTailEmb]
  · simp [fk, hk]

end
