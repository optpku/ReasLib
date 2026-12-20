/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Linear systems with interval constraints

The general primal system pairs a vector `x` with its matrix image `A *ᵥ x` and assigns a real
interval to each coordinate of the pair. Unrestricted input coordinates and upper-bounded
output coordinates encode `A *ᵥ x ≤ a`. Nonnegative input coordinates and singleton output
intervals encode `0 ≤ x` and `A *ᵥ x = a`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 22.
-/

public section

open scoped BigOperators Matrix

/-- A family of real intervals indexed by `Fin N`, interpreted as convex subsets of `ℝ`. -/
abbrev RealIntervalFamily (N : ℕ) := { I : Fin N → Set ℝ // ∀ j, Convex ℝ (I j) }

/-- Given `N = m + n`, a real coefficient matrix `A = (αᵢⱼ)`, and real
intervals `I₁, ..., I_N`, the general primal system is the set of all `ζ : Fin (n + m) → ℝ`
such that `ζ_j ∈ I_j` for every `j = 1, ..., N` and
`ζ_{n+i} = ∑_{j=1}^n αᵢⱼ ζ_j` for every `i = 1, ..., m`. -/
@[expose] def Matrix.intervalFeasibleSet
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : RealIntervalFamily (n + m)) : Set (Fin (n + m) → ℝ) :=
  {ζ |
    (∀ j, ζ j ∈ I.1 j) ∧
      ∀ i, ζ (Fin.natAdd n i) = ∑ j, A i j * ζ (Fin.castAdd m j)}

/-- A coordinate vector lies in the interval feasible set exactly when each coordinate
belongs to its interval and the output block is the matrix product of the input block. -/
theorem Matrix.mem_intervalFeasibleSet_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (I : RealIntervalFamily (n + m)) (ζ : Fin (n + m) → ℝ) :
    ζ ∈ A.intervalFeasibleSet I ↔
      (∀ j, ζ j ∈ I.1 j) ∧
        ∀ i, ζ (Fin.natAdd n i) = ∑ j, A i j * ζ (Fin.castAdd m j) :=
  Iff.rfl

private lemma RealIntervalFamily.upperBounds_convex
    {m n : ℕ} (a : Fin m → ℝ) :
    ∀ j : Fin (n + m),
      Convex ℝ
        (Fin.addCases (m := n) (n := m)
          (fun _ : Fin n => (Set.univ : Set ℝ))
          (fun i : Fin m => Set.Iic (a i)) j) := by
  intro j
  cases j using Fin.addCases with
  | left j =>
      simpa using (convex_univ : Convex ℝ (Set.univ : Set ℝ))
  | right i =>
      simpa using (convex_Iic (a i))

/-- The interval family with unrestricted first coordinates and upper-bounded last
coordinates determined by `a`. -/
abbrev RealIntervalFamily.upperBounds
    {m n : ℕ} (a : Fin m → ℝ) : RealIntervalFamily (n + m) :=
  ⟨Fin.addCases (m := n) (n := m)
      (fun _ : Fin n => (Set.univ : Set ℝ))
      (fun i : Fin m => Set.Iic (a i)),
    by as_aux_lemma => exact RealIntervalFamily.upperBounds_convex a⟩

/-- The system `A x ≤ a` is represented by the general primal system with
`I_j = (-∞, +∞)` for `j = 1, ..., n` and `I_{n+i} = (-∞, a_i]` for `i = 1, ..., m`. -/
theorem Matrix.mem_intervalFeasibleSet_upperBounds_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin.addCases (m := n) (n := m) x (A.mulVec x) ∈
        Matrix.intervalFeasibleSet A (RealIntervalFamily.upperBounds (n := n) a) ↔
      A.mulVec x ≤ a := by
  rw [Matrix.mem_intervalFeasibleSet_iff]
  constructor
  · intro hz i
    -- Evaluating the interval-membership condition on the right block gives the inequalities.
    have hi := hz.1 (Fin.natAdd n i)
    simpa [RealIntervalFamily.upperBounds] using hi
  · intro hx
    refine ⟨?_, ?_⟩
    · intro j
      -- Split the index between the unrestricted `x`-coordinates and the bounded
      -- `A.mulVec x`-coordinates.
      cases j using Fin.addCases with
      | left j =>
          simp
      | right i =>
          simpa [RealIntervalFamily.upperBounds] using hx i
    · intro i
      -- The defining equations on the last block are exactly the formula for `A.mulVec x`.
      simp [Matrix.mulVec, dotProduct]

private lemma RealIntervalFamily.nonnegativeAndFixed_convex
    {m n : ℕ} (a : Fin m → ℝ) :
    ∀ j : Fin (n + m),
      Convex ℝ
        (Fin.addCases (m := n) (n := m)
          (fun _ : Fin n => Set.Ici (0 : ℝ))
          (fun i : Fin m => ({a i} : Set ℝ)) j) := by
  intro j
  -- Split the family into the nonnegative half-lines on the left block and the singleton
  -- intervals on the right block.
  cases j using Fin.addCases with
  | left j =>
      simpa using (convex_Ici (0 : ℝ))
  | right i =>
      simp

/-- The interval family with nonnegative first coordinates and fixed last coordinates given by
`a`. -/
abbrev RealIntervalFamily.nonnegativeAndFixed
    {m n : ℕ} (a : Fin m → ℝ) : RealIntervalFamily (n + m) :=
  ⟨Fin.addCases (m := n) (n := m)
      (fun _ : Fin n => Set.Ici (0 : ℝ))
      (fun i : Fin m => ({a i} : Set ℝ)),
    by as_aux_lemma => exact RealIntervalFamily.nonnegativeAndFixed_convex a⟩

private lemma Matrix.nonnegativeAndFixed_membership_iff
    {m n : ℕ} (a : Fin m → ℝ) (x : Fin n → ℝ) :
    (∀ j : Fin (n + m),
      Fin.addCases (m := n) (n := m) x a j ∈
        (RealIntervalFamily.nonnegativeAndFixed (n := n) a).1 j) ↔ 0 ≤ x := by
  constructor
  · intro hz j
    -- Read the first block of interval constraints as the nonnegativity conditions on `x`.
    have hj := hz (Fin.castAdd m j)
    simpa [RealIntervalFamily.nonnegativeAndFixed] using hj
  · intro hx j
    -- Split the index so the right block is automatic singleton membership and the left block
    -- is exactly `hx`.
    cases j using Fin.addCases with
    | left j =>
        simpa [RealIntervalFamily.nonnegativeAndFixed] using hx j
    | right i =>
        simp

private lemma Matrix.appended_tail_equations_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) (x : Fin n → ℝ) :
    (∀ i : Fin m,
      Fin.addCases (m := n) (n := m) x a (Fin.natAdd n i) =
        ∑ j : Fin n,
          A i j * Fin.addCases (m := n) (n := m) x a (Fin.castAdd m j)) ↔
      A.mulVec x = a := by
  constructor
  · intro h
    -- Evaluate the tail equations coordinatewise and rewrite them as `A.mulVec x = a`.
    ext i
    simpa [Matrix.mulVec, dotProduct] using (h i).symm
  · intro h i
    -- Conversely, each coordinate of `A.mulVec x = a` is one of the defining tail equations.
    have hi := congrArg (fun v => v i) h
    simpa [Matrix.mulVec, dotProduct] using hi.symm

/-- The system `x ≥ 0`, `A x = a` is represented by the general primal system with
`I_j = [0, +∞)` for `j = 1, ..., n` and `I_{n+i} = {a_i}` for `i = 1, ..., m`. -/
theorem Matrix.mem_intervalFeasibleSet_nonnegativeAndFixed_iff
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) (x : Fin n → ℝ) :
    Fin.addCases (m := n) (n := m) x a ∈
        Matrix.intervalFeasibleSet A (RealIntervalFamily.nonnegativeAndFixed (n := n) a) ↔
      0 ≤ x ∧ A.mulVec x = a := by
  rw [Matrix.mem_intervalFeasibleSet_iff]
  -- Rewrite the two conjuncts using the dedicated helper lemmas.
  rw [Matrix.nonnegativeAndFixed_membership_iff,
    Matrix.appended_tail_equations_iff]
