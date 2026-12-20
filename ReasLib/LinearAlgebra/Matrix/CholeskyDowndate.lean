/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Basic.Real.Basic
public import ReasLib.LinearAlgebra.Matrix.UnitLowerTriangular
import Mathlib.Tactic.SplitIfs

/-!
# Negative rank-one LDL downdate

Given a lower factor `L`, a diagonal `d`, and a forward-solve vector `p`,
a backward sweep computes the scalar sequence, updated diagonal, and correction
coefficients. The terminal scalar is floored at `εM`, starting from one minus
the sum of `p i ^ 2 / d i`. A second backward sweep computes the auxiliary
vectors used to correct the strictly lower entries of `L`.

`Matrix.CholeskyDowndate.recurrences` collects the scalar, diagonal, coefficient,
auxiliary-vector, and factor update identities. The admissibility predicate
records unit lower triangularity and the positivity conditions on the divisors.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 1.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Matrix.CholeskyDowndate

variable {n : Nat}

-- The exposed output definitions reduce through the private working states.
section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- Working registers for the terminal-inclusive scalars, updated diagonal entries,
and correction coefficients. -/
private abbrev ScalarState (n : Nat) :=
  (Fin (n + 1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)

/-- Initialize the terminal scalar at the safeguarded value and all other registers at zero. -/
private def initScalars (d p : Fin n → ℝ) (εM : ℝ) : ScalarState n :=
  ⟨Function.update
      (fun _ ↦ 0)
      (Fin.last n)
      (max εM (1 - Finset.sum Finset.univ (fun i : Fin n ↦ (p i) ^ 2 / d i))),
    fun _ ↦ 0, fun _ ↦ 0⟩

/-- Read the successor scalar and write the scalar, updated diagonal, and correction
coefficient at pivot `j`. -/
private def scalarStep (d p : Fin n → ℝ) (j : Fin n) (state : ScalarState n) : ScalarState n :=
  let tj := state.1 j.succ + (p j) ^ 2 / d j
  let barDj := d j * state.1 j.succ / tj
  let betaj := -(p j) / (d j * state.1 j.succ)
  ⟨Function.update state.1 (Fin.castSucc j) tj,
    Function.update state.2.1 j barDj,
    Function.update state.2.2 j betaj⟩

/-- The scalar state after the first `k` backward steps, constant once all pivots have
been processed. -/
private def scalarStateAt (d p : Fin n → ℝ) (εM : ℝ) : Nat → ScalarState n
  | 0 => initScalars d p εM
  | k + 1 =>
      if hk : k < n then
        scalarStep d p (Fin.rev ⟨k, hk⟩) (scalarStateAt d p εM k)
      else
        scalarStateAt d p εM k

/-- The terminal-inclusive scalar register after all backward pivots have been processed. -/
private def tFromP (d p : Fin n → ℝ) (εM : ℝ) : Fin (n + 1) → ℝ :=
  (scalarStateAt d p εM n).1

/-- The diagonal register after all backward pivots have been processed. -/
private def barDFromP (d p : Fin n → ℝ) (εM : ℝ) : Fin n → ℝ :=
  (scalarStateAt d p εM n).2.1

/-- The correction coefficient register after all backward pivots have been processed. -/
private def betaFromP (d p : Fin n → ℝ) (εM : ℝ) : Fin n → ℝ :=
  (scalarStateAt d p εM n).2.2

/-- Working auxiliary-vector entries indexed by pivot stage and then by row. -/
private abbrev WState (n : Nat) := Fin n → Fin n → ℝ

/-- Initialize every stage and row entry of the auxiliary vectors at zero. -/
private def initW : WState n := fun _ _ ↦ 0

/-- Write the auxiliary vector at pivot `j` using `p j` on the diagonal, the successor
vector and column `j` below the diagonal, and zero above it. -/
private def wStep
    (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) (j : Fin n)
    (state : WState n) : WState n :=
  let nextWj : Fin n → ℝ := fun r ↦
    if _ : r = j then
      p j
    else if hjr : j < r then
      let jNext : Fin n := ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjr) r.is_lt⟩
      state jNext r + p j * L r j
    else
      0
  Function.update state j nextWj

/-- The auxiliary-vector state after the first `k` backward steps, constant once all
pivots have been processed. -/
private def wStateAt
    (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Nat → WState n
  | 0 => initW
  | k + 1 =>
      if hk : k < n then
        wStep L p (Fin.rev ⟨k, hk⟩) (wStateAt L p k)
      else
        wStateAt L p k

/-- The stage-indexed auxiliary vectors read from the completed backward sweep. -/
private def wFromP (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  wStateAt L p n

/-- The matrix obtained by adding the coefficient times the successor auxiliary entry
below the diagonal of `L`, with all other entries unchanged. -/
private def barLFromP (L : Matrix (Fin n) (Fin n) ℝ) (d p : Fin n → ℝ) (εM : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun r j ↦
  if hjr : j.1 < r.1 then
    let jNext : Fin n := ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjr) r.is_lt⟩
    L r j + betaFromP d p εM j * wFromP L p jNext r
  else
    L r j

/-- The scalar sequence of the negative rank-one LDL downdate from diagonal `d` and solve
vector `p`, initialized at the terminal slot using the floor `εM`. -/
def t (d p : Fin n → ℝ) (εM : ℝ) : Fin (n + 1) → ℝ :=
  tFromP d p εM

/-- The updated diagonal entries from the backward downdate with diagonal `d`, solve
vector `p`, and floor `εM`. -/
def barD (d p : Fin n → ℝ) (εM : ℝ) : Fin n → ℝ :=
  barDFromP d p εM

/-- The per-pivot correction coefficients from the backward downdate with diagonal `d`,
solve vector `p`, and floor `εM`. -/
def beta (d p : Fin n → ℝ) (εM : ℝ) : Fin n → ℝ :=
  betaFromP d p εM

/-- The auxiliary vectors of the backward downdate from `L` and solve vector `p`, indexed
first by pivot stage and then by row. -/
def w (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    Fin n → Fin n → ℝ :=
  wFromP L p

/-- The updated lower factor obtained from `L` by applying the downdate corrections to
its strict-lower entries. -/
def barL (L : Matrix (Fin n) (Fin n) ℝ) (d p : Fin n → ℝ) (εM : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  barLFromP L d p εM

/-- The numerical admissibility conditions for the LDL downdate: `L` is unit lower
triangular, the threshold `εM` is positive, and each diagonal entry `d i` and derived scalar
`t d p εM j` is positive. These conditions ensure the divisors in the recurrences are nonzero. -/
def wellDefined
    (L : Matrix (Fin n) (Fin n) ℝ) (d p : Fin n → ℝ) (εM : ℝ) : Prop :=
  L.IsUnitLowerTriangular ∧
    0 < εM ∧
    (∀ i : Fin n, 0 < d i) ∧
    ∀ j : Fin (n + 1), 0 < t d p εM j

end

variable (L : Matrix (Fin n) (Fin n) ℝ) (d p : Fin n → ℝ) (εM : ℝ)

/-- The terminal scalar stays at its safeguarded initial value throughout the backward sweep. -/
private theorem scalarStateAt_last
    (d p : Fin n → ℝ) (εM : ℝ) :
    ∀ k : Nat,
      (scalarStateAt d p εM k).1 (Fin.last n) =
        max εM (1 - Finset.sum Finset.univ (fun i : Fin n ↦ (p i) ^ 2 / d i))
  | 0 => by
      -- The initial state stores the safeguarded terminal value exactly in the last slot.
      simp [scalarStateAt, initScalars]
  | k + 1 => by
      -- Each backward step rewrites only a predecessor slot, so the last slot persists.
      by_cases hk : k < n
      · have hstep :
            scalarStateAt d p εM (k + 1) =
              scalarStep d p (Fin.rev ⟨k, hk⟩) (scalarStateAt d p εM k) := by
          simp [scalarStateAt, hk]
        rw [hstep]
        dsimp [scalarStep]
        rw [Function.update_of_ne (Fin.castSucc_ne_last (Fin.rev ⟨k, hk⟩)).symm]
        exact scalarStateAt_last d p εM k
      · simp [scalarStateAt, hk, scalarStateAt_last d p εM k]

/-- Stage `k + 1` stores the new scalar, diagonal entry, and correction coefficient
at its reverse pivot using the successor scalar from stage `k`. -/
private theorem scalarStateAt_write_rev
    (d p : Fin n → ℝ) (εM : ℝ) {k : Nat} (hk : k < n) {j : Fin n}
    (hj : Fin.rev ⟨k, hk⟩ = j) :
    (scalarStateAt d p εM (k + 1)).1 (Fin.castSucc j) =
        (scalarStateAt d p εM k).1 j.succ + (p j) ^ 2 / d j ∧
      (scalarStateAt d p εM (k + 1)).2.1 j =
        d j * (scalarStateAt d p εM k).1 j.succ /
          (scalarStateAt d p εM (k + 1)).1 (Fin.castSucc j) ∧
      (scalarStateAt d p εM (k + 1)).2.2 j =
        -(p j) / (d j * (scalarStateAt d p εM k).1 j.succ) := by
  -- Unfolding one recursive step exposes the three pivot writes directly.
  subst hj
  simp [scalarStateAt, hk, scalarStep]

/-- If stage `k` processes pivot `j`, every genuine stage from `k` onward has pivot
at most `j`. -/
private theorem rev_stage_le_processed
    {k l : Nat} (hk : k < n) {j : Fin n}
    (hj : Fin.rev ⟨k, hk⟩ = j) (hstage : k + l < n) :
    Fin.rev ⟨k + l, hstage⟩ ≤ j := by
  -- Reverse order turns the monotone stage counter into an antitone pivot order.
  subst hj
  have hkl : (⟨k, hk⟩ : Fin n) ≤ ⟨k + l, hstage⟩ := by
    change k ≤ k + l
    exact Nat.le_add_right k l
  exact Fin.rev_anti hkl

/-- If stage `k` processes pivot `j`, every strictly later genuine stage has pivot
strictly below `j`. -/
private theorem rev_later_stage_lt_processed
    {k l : Nat} (hk : k < n) {j : Fin n}
    (hj : Fin.rev ⟨k, hk⟩ = j) (hstage : k + 1 + l < n) :
    Fin.rev ⟨k + 1 + l, hstage⟩ < j := by
  -- A later stage has a larger counter, so reverse order gives a smaller pivot.
  subst hj
  have hkl : (⟨k, hk⟩ : Fin n) < ⟨k + 1 + l, hstage⟩ := by
    change k < k + 1 + l
    omega
  exact Fin.rev_strictAnti hkl

/-- From the stage processing pivot `j` onward, the successor scalar slot
`j.succ` stays fixed. -/
private theorem scalarStateAt_succ_stable
    (d p : Fin n → ℝ) (εM : ℝ) {k : Nat} (hk : k < n) {j : Fin n}
    (hj : Fin.rev ⟨k, hk⟩ = j) :
    ∀ l : Nat,
      (scalarStateAt d p εM (k + l)).1 j.succ =
        (scalarStateAt d p εM k).1 j.succ
  | 0 => by
      rfl
  | l + 1 => by
      -- Later stages can only rewrite predecessor slots of `j.succ`, never `j.succ` itself.
      by_cases hstage : k + l < n
      · have hle : Fin.rev ⟨k + l, hstage⟩ ≤ j :=
          rev_stage_le_processed hk hj hstage
        have hlt : Fin.castSucc (Fin.rev ⟨k + l, hstage⟩) < j.succ := by
          exact Fin.castSucc_lt_succ_iff.mpr hle
        have hne : Fin.castSucc (Fin.rev ⟨k + l, hstage⟩) ≠ j.succ := ne_of_lt hlt
        have hstep :
            scalarStateAt d p εM (k + (l + 1)) =
              scalarStep d p (Fin.rev ⟨k + l, hstage⟩) (scalarStateAt d p εM (k + l)) := by
          have hadd : k + (l + 1) = (k + l) + 1 := by
            omega
          rw [hadd]
          simp [scalarStateAt, hstage]
        rw [hstep]
        dsimp [scalarStep]
        rw [Function.update_of_ne hne.symm]
        exact scalarStateAt_succ_stable d p εM hk hj l
      · -- Once the stage counter leaves `Fin n`, the recursion stops changing the state.
        have hconst :
            scalarStateAt d p εM (k + (l + 1)) =
              scalarStateAt d p εM (k + l) := by
          have hadd : k + (l + 1) = (k + l) + 1 := by
            omega
          rw [hadd]
          simp [scalarStateAt, hstage]
        rw [hconst]
        exact scalarStateAt_succ_stable d p εM hk hj l

/-- Once pivot `j` is processed, its scalar, diagonal entry, and correction
coefficient stay fixed. -/
private theorem scalarStateAt_processed_stable
    (d p : Fin n → ℝ) (εM : ℝ) {k : Nat} (hk : k < n) {j : Fin n}
    (hj : Fin.rev ⟨k, hk⟩ = j) :
    ∀ l : Nat,
      (scalarStateAt d p εM (k + 1 + l)).1 (Fin.castSucc j) =
          (scalarStateAt d p εM (k + 1)).1 (Fin.castSucc j) ∧
        (scalarStateAt d p εM (k + 1 + l)).2.1 j =
        (scalarStateAt d p εM (k + 1)).2.1 j ∧
      (scalarStateAt d p εM (k + 1 + l)).2.2 j =
          (scalarStateAt d p εM (k + 1)).2.2 j
  | 0 => by
      simp
  | l + 1 => by
      -- After stage `k + 1`, all later pivots are strictly smaller than `j`.
      by_cases hstage : k + 1 + l < n
      · have hlt : Fin.rev ⟨k + 1 + l, hstage⟩ < j :=
          rev_later_stage_lt_processed hk hj hstage
        have hltT : Fin.castSucc (Fin.rev ⟨k + 1 + l, hstage⟩) < Fin.castSucc j := by
          exact hlt
        have hneT : Fin.castSucc (Fin.rev ⟨k + 1 + l, hstage⟩) ≠ Fin.castSucc j :=
          ne_of_lt hltT
        have hne : Fin.rev ⟨k + 1 + l, hstage⟩ ≠ j := ne_of_lt hlt
        have hstep :
            scalarStateAt d p εM (k + 1 + (l + 1)) =
              scalarStep d p (Fin.rev ⟨k + 1 + l, hstage⟩) (scalarStateAt d p εM (k + 1 + l)) := by
          have hadd : k + 1 + (l + 1) = (k + 1 + l) + 1 := by
            omega
          rw [hadd]
          simp [scalarStateAt, hstage]
        rw [hstep]
        dsimp [scalarStep]
        constructor
        · rw [Function.update_of_ne hneT.symm]
          exact (scalarStateAt_processed_stable d p εM hk hj l).1
        · constructor
          · rw [Function.update_of_ne hne.symm]
            exact (scalarStateAt_processed_stable d p εM hk hj l).2.1
          · rw [Function.update_of_ne hne.symm]
            exact (scalarStateAt_processed_stable d p εM hk hj l).2.2
      · -- After the last genuine pivot, recursive calls are definitionally constant.
        have hconst :
            scalarStateAt d p εM (k + 1 + (l + 1)) =
              scalarStateAt d p εM (k + 1 + l) := by
          have hadd : k + 1 + (l + 1) = (k + 1 + l) + 1 := by
            omega
          rw [hadd]
          simp [scalarStateAt, hstage]
        rw [hconst]
        exact scalarStateAt_processed_stable d p εM hk hj l

/-- The stage that processes `j` writes `p j` on the diagonal and the successor
auxiliary entry plus `p j * L r j` for each `r > j`. -/
private theorem wStateAt_write_rev
    (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) {k : Nat} (hk : k < n) {j : Fin n}
    (hj : Fin.rev ⟨k, hk⟩ = j) :
    wStateAt L p (k + 1) j j = p j ∧
      ∀ {r : Fin n} (hjr : j.1 < r.1),
        let jNext : Fin n := ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjr) r.is_lt⟩
        wStateAt L p (k + 1) j r = wStateAt L p k jNext r + p j * L r j := by
  -- Unfolding the unique row update exposes both the diagonal and off-diagonal formulas.
  subst j
  constructor
  · simp [wStateAt, hk, wStep]
  · intro r hjr
    have hrj : r ≠ Fin.rev ⟨k, hk⟩ := ne_of_gt hjr
    have hstep :
        wStateAt L p (k + 1) =
          wStep L p (Fin.rev ⟨k, hk⟩) (wStateAt L p k) := by
      simp [wStateAt, hk]
    rw [hstep]
    dsimp [wStep]
    rw [Function.update_self]
    split_ifs with hEq hlt
    · exact False.elim (hrj hEq)
    · rfl
    · exact False.elim (hlt hjr)

/-- Once pivot `j` is processed, its auxiliary vector stays fixed. -/
private theorem wStateAt_processed_row_stable
    (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) {k : Nat} (hk : k < n) {j : Fin n}
    (hj : Fin.rev ⟨k, hk⟩ = j) (r : Fin n) :
    ∀ l : Nat,
      wStateAt L p (k + 1 + l) j r =
        wStateAt L p (k + 1) j r
  | 0 => by
      rfl
  | l + 1 => by
      -- Once row `j` is written, later stages update only strictly smaller rows.
      by_cases hstage : k + 1 + l < n
      · have hlt : Fin.rev ⟨k + 1 + l, hstage⟩ < j :=
          rev_later_stage_lt_processed hk hj hstage
        have hne : Fin.rev ⟨k + 1 + l, hstage⟩ ≠ j := ne_of_lt hlt
        have hstep :
            wStateAt L p (k + 1 + (l + 1)) =
              wStep L p (Fin.rev ⟨k + 1 + l, hstage⟩) (wStateAt L p (k + 1 + l)) := by
          have hadd : k + 1 + (l + 1) = (k + 1 + l) + 1 := by
            omega
          rw [hadd]
          simp [wStateAt, hstage]
        rw [hstep]
        dsimp [wStep]
        rw [Function.update_of_ne hne.symm]
        exact wStateAt_processed_row_stable L p hk hj r l
      · -- No further genuine stages means the row stays definitionally unchanged.
        have hconst :
            wStateAt L p (k + 1 + (l + 1)) =
              wStateAt L p (k + 1 + l) := by
          have hadd : k + 1 + (l + 1) = (k + 1 + l) + 1 := by
            omega
          rw [hadd]
          simp [wStateAt, hstage]
        rw [hconst]
        exact wStateAt_processed_row_stable L p hk hj r l

/-- At the stage that processes `j`, every auxiliary vector at a larger pivot
is already fixed. -/
private theorem wStateAt_larger_row_stable
    (L : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) {k : Nat} (hk : k < n) {j i r : Fin n}
    (hj : Fin.rev ⟨k, hk⟩ = j) (hji : j < i) :
    ∀ l : Nat,
      wStateAt L p (k + l) i r =
        wStateAt L p k i r
  | 0 => by
      rfl
  | l + 1 => by
      -- Every stage from `k` onward rewrites a row at most `j`, so it misses any larger row.
      by_cases hstage : k + l < n
      · have hle : Fin.rev ⟨k + l, hstage⟩ ≤ j :=
          rev_stage_le_processed hk hj hstage
        have hlt : Fin.rev ⟨k + l, hstage⟩ < i := lt_of_le_of_lt hle hji
        have hne : Fin.rev ⟨k + l, hstage⟩ ≠ i := ne_of_lt hlt
        have hstep :
            wStateAt L p (k + (l + 1)) =
              wStep L p (Fin.rev ⟨k + l, hstage⟩) (wStateAt L p (k + l)) := by
          have hadd : k + (l + 1) = (k + l) + 1 := by
            omega
          rw [hadd]
          simp [wStateAt, hstage]
        rw [hstep]
        dsimp [wStep]
        rw [Function.update_of_ne hne.symm]
        exact wStateAt_larger_row_stable L p hk hj hji l
      · -- Beyond the last true stage the recursion is constant, so the larger row remains fixed.
        have hconst :
            wStateAt L p (k + (l + 1)) =
              wStateAt L p (k + l) := by
          have hadd : k + (l + 1) = (k + l) + 1 := by
            omega
          rw [hadd]
          simp [wStateAt, hstage]
        rw [hconst]
        exact wStateAt_larger_row_stable L p hk hj hji l

/-- The terminal scalar is the maximum of `εM` and one minus the sum of the terms
`(p i)^2 / d i`. -/
theorem tLast_eq :
    t d p εM (Fin.last n) =
      max εM (1 - Finset.sum Finset.univ (fun i : Fin n ↦ (p i) ^ 2 / d i)) := by
  simpa [t, tFromP] using scalarStateAt_last d p εM n

/-- The scalar at pivot `j` is its successor scalar plus `(p j)^2 / d j`. -/
theorem tStep_eq
    (j : Fin n) :
    t d p εM (Fin.castSucc j) = t d p εM j.succ + (p j) ^ 2 / d j := by
  let k : Nat := (Fin.rev j).1
  have hk : k < n := (Fin.rev j).is_lt
  have hkLe : k ≤ n := Nat.le_of_lt hk
  have hkSuccLe : k + 1 ≤ n := Nat.succ_le_of_lt hk
  have hj : Fin.rev ⟨k, hk⟩ = j := by
    change Fin.rev (Fin.rev j) = j
    exact Fin.rev_rev j
  have hwrite :
      (scalarStateAt d p εM (k + 1)).1 (Fin.castSucc j) =
        (scalarStateAt d p εM k).1 j.succ + (p j) ^ 2 / d j := by
    -- The stage that processes `j` writes exactly the scalar recurrence.
    exact (scalarStateAt_write_rev d p εM hk hj).1
  have hsucc :
      (scalarStateAt d p εM n).1 j.succ =
        (scalarStateAt d p εM k).1 j.succ := by
    -- The successor slot was already finalized before row `j` is processed.
    simpa [Nat.add_sub_of_le hkLe] using
      scalarStateAt_succ_stable d p εM hk hj (n - k)
  have hprocessed :
      (scalarStateAt d p εM n).1 (Fin.castSucc j) =
        (scalarStateAt d p εM (k + 1)).1 (Fin.castSucc j) := by
    -- Once row `j` is written, later stages never revisit its scalar slot.
    simpa [Nat.add_assoc, Nat.add_sub_of_le hkSuccLe] using
      (scalarStateAt_processed_stable d p εM hk hj (n - (k + 1))).1
  calc
    t d p εM (Fin.castSucc j)
        = (scalarStateAt d p εM n).1 (Fin.castSucc j) := rfl
    _ = (scalarStateAt d p εM (k + 1)).1 (Fin.castSucc j) := hprocessed
    _ = (scalarStateAt d p εM k).1 j.succ + (p j) ^ 2 / d j := hwrite
    _ = t d p εM j.succ + (p j) ^ 2 / d j := by
          rw [← hsucc]
          rfl

/-- The updated diagonal entry satisfies `barD j = d j * t_(j+1) / t_j`. -/
theorem barD_apply
    (j : Fin n) :
    barD d p εM j = d j * t d p εM j.succ / t d p εM (Fin.castSucc j) := by
  let k : Nat := (Fin.rev j).1
  have hk : k < n := (Fin.rev j).is_lt
  have hkLe : k ≤ n := Nat.le_of_lt hk
  have hkSuccLe : k + 1 ≤ n := Nat.succ_le_of_lt hk
  have hj : Fin.rev ⟨k, hk⟩ = j := by
    change Fin.rev (Fin.rev j) = j
    exact Fin.rev_rev j
  have hwrite :
      (scalarStateAt d p εM (k + 1)).2.1 j =
        d j * (scalarStateAt d p εM k).1 j.succ /
          (scalarStateAt d p εM (k + 1)).1 (Fin.castSucc j) := by
    -- The local scalar write already has the desired `barD` shape.
    exact (scalarStateAt_write_rev d p εM hk hj).2.1
  have hsucc :
      (scalarStateAt d p εM n).1 j.succ =
        (scalarStateAt d p εM k).1 j.succ := by
    -- The successor slot is final before row `j` is processed.
    simpa [Nat.add_sub_of_le hkLe] using
      scalarStateAt_succ_stable d p εM hk hj (n - k)
  have hprocessed :
      (scalarStateAt d p εM n).1 (Fin.castSucc j) =
          (scalarStateAt d p εM (k + 1)).1 (Fin.castSucc j) ∧
        (scalarStateAt d p εM n).2.1 j =
          (scalarStateAt d p εM (k + 1)).2.1 j ∧
        (scalarStateAt d p εM n).2.2 j =
          (scalarStateAt d p εM (k + 1)).2.2 j := by
    -- After stage `k + 1`, the public scalar entries for row `j` are frozen.
    simpa [Nat.add_assoc, Nat.add_sub_of_le hkSuccLe] using
      scalarStateAt_processed_stable d p εM hk hj (n - (k + 1))
  calc
    barD d p εM j
        = (scalarStateAt d p εM n).2.1 j := rfl
    _ = (scalarStateAt d p εM (k + 1)).2.1 j := hprocessed.2.1
    _ = d j * (scalarStateAt d p εM k).1 j.succ /
          (scalarStateAt d p εM (k + 1)).1 (Fin.castSucc j) := hwrite
    _ = d j * t d p εM j.succ / t d p εM (Fin.castSucc j) := by
          rw [← hsucc, ← hprocessed.1]
          rfl

/-- The update coefficient satisfies `beta j = -p j / (d j * t_(j+1))`. -/
theorem beta_apply
    (j : Fin n) :
    beta d p εM j = -(p j) / (d j * t d p εM j.succ) := by
  let k : Nat := (Fin.rev j).1
  have hk : k < n := (Fin.rev j).is_lt
  have hkLe : k ≤ n := Nat.le_of_lt hk
  have hkSuccLe : k + 1 ≤ n := Nat.succ_le_of_lt hk
  have hj : Fin.rev ⟨k, hk⟩ = j := by
    change Fin.rev (Fin.rev j) = j
    exact Fin.rev_rev j
  have hwrite :
      (scalarStateAt d p εM (k + 1)).2.2 j =
        -(p j) / (d j * (scalarStateAt d p εM k).1 j.succ) := by
    -- The pivot-stage write stores the displayed coefficient formula.
    exact (scalarStateAt_write_rev d p εM hk hj).2.2
  have hsucc :
      (scalarStateAt d p εM n).1 j.succ =
        (scalarStateAt d p εM k).1 j.succ := by
    -- The denominator `t_(j+1)` is already final before processing `j`.
    simpa [Nat.add_sub_of_le hkLe] using
      scalarStateAt_succ_stable d p εM hk hj (n - k)
  have hprocessed :
      (scalarStateAt d p εM n).2.2 j =
        (scalarStateAt d p εM (k + 1)).2.2 j := by
    -- Later scalar stages do not revisit `beta j`.
    simpa [Nat.add_assoc, Nat.add_sub_of_le hkSuccLe] using
      (scalarStateAt_processed_stable d p εM hk hj (n - (k + 1))).2.2
  calc
    beta d p εM j = (scalarStateAt d p εM n).2.2 j := rfl
    _ = (scalarStateAt d p εM (k + 1)).2.2 j := hprocessed
    _ = -(p j) / (d j * (scalarStateAt d p εM k).1 j.succ) := hwrite
    _ = -(p j) / (d j * t d p εM j.succ) := by
          rw [← hsucc]
          rfl

/-- The diagonal auxiliary entry satisfies `w_j^(j) = p j`. -/
theorem w_diag
    (j : Fin n) :
    w L p j j = p j :=
  let k : Nat := (Fin.rev j).1
  have hk : k < n := by
    simpa [k] using (Fin.rev j).is_lt
  have hkSuccLe : k + 1 ≤ n := Nat.succ_le_of_lt hk
  have hj : Fin.rev ⟨k, hk⟩ = j := by
    subst k
    change Fin.rev (Fin.rev j) = j
    exact Fin.rev_rev j
  have hwrite :
      wStateAt L p (k + 1) j j = p j := by
    -- The pivot stage writes the diagonal auxiliary entry directly as `p j`.
    simpa using (wStateAt_write_rev L p hk hj).1
  have hprocessed :
      wStateAt L p n j j = wStateAt L p (k + 1) j j := by
    -- After row `j` is written, later stages touch only smaller rows.
    simpa [Nat.add_assoc, Nat.add_sub_of_le hkSuccLe] using
      wStateAt_processed_row_stable L p hk hj j (n - (k + 1))
  by
    simpa [w, wFromP] using hprocessed.trans hwrite

/-- For `j < r`, the auxiliary vector satisfies `w_r^(j) = w_r^(j+1) + p j * l_rj`. -/
theorem w_step
    (r j : Fin n) (hjr : j.1 < r.1) :
    let jNext : Fin n := ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjr) r.is_lt⟩
    w L p j r = w L p jNext r + p j * L r j :=
  let k : Nat := (Fin.rev j).1
  have hk : k < n := by
    simpa [k] using (Fin.rev j).is_lt
  have hkLe : k ≤ n := Nat.le_of_lt hk
  have hkSuccLe : k + 1 ≤ n := Nat.succ_le_of_lt hk
  have hj : Fin.rev ⟨k, hk⟩ = j := by
    subst k
    change Fin.rev (Fin.rev j) = j
    exact Fin.rev_rev j
  let jNext : Fin n := ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjr) r.is_lt⟩
  have hjNext : j < jNext := by
    change j.1 < j.1 + 1
    exact Nat.lt_succ_self _
  have hwrite :
      wStateAt L p (k + 1) j r =
        wStateAt L p k jNext r + p j * L r j := by
    -- The row written at stage `k + 1` is exactly the off-diagonal recurrence.
    simpa [jNext] using (wStateAt_write_rev L p hk hj).2 (r := r) hjr
  have hprocessed :
      wStateAt L p n j r = wStateAt L p (k + 1) j r := by
    -- Later stages do not modify the row that has just been written.
    simpa [Nat.add_assoc, Nat.add_sub_of_le hkSuccLe] using
      wStateAt_processed_row_stable L p hk hj r (n - (k + 1))
  have hnext :
      wStateAt L p n jNext r = wStateAt L p k jNext r := by
    -- The next row was already final before processing the current pivot.
    simpa [Nat.add_sub_of_le hkLe] using
      wStateAt_larger_row_stable (L := L) (p := p) (hk := hk) (hj := hj)
        (i := jNext) (r := r) hjNext (n - k)
  have hfinal :
      wStateAt L p n j r = wStateAt L p n jNext r + p j * L r j := by
    calc
      wStateAt L p n j r = wStateAt L p (k + 1) j r := hprocessed
      _ = wStateAt L p k jNext r + p j * L r j := hwrite
      _ = wStateAt L p n jNext r + p j * L r j := by
            rw [hnext]
  by
    simpa [w, wFromP, jNext] using hfinal

/-- For `j < r`, the entry `L r j` is corrected by the coefficient at `j` times
the auxiliary entry at row `r` from the successor stage. -/
theorem barL_apply
    (r j : Fin n) (hjr : j.1 < r.1) :
    let jNext : Fin n := ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjr) r.is_lt⟩
    barL L d p εM r j = L r j + beta d p εM j * w L p jNext r := by
  simp only [barL, barLFromP, dite_eq_left hjr, beta, w]

/-- The negative rank-one LDL downdate outputs satisfy the seven backward recurrence laws
for the terminal scalar, pivot scalar, updated diagonal, correction coefficient,
diagonal and strict-lower auxiliary entries, and strict-lower factor entries. -/
theorem recurrences :
    t d p εM (Fin.last n) =
        max εM (1 - Finset.sum Finset.univ (fun i : Fin n ↦ (p i) ^ 2 / d i)) ∧
      (∀ j : Fin n, t d p εM (Fin.castSucc j) = t d p εM j.succ + (p j) ^ 2 / d j) ∧
      (∀ j : Fin n, barD d p εM j = d j * t d p εM j.succ / t d p εM (Fin.castSucc j)) ∧
      (∀ j : Fin n, beta d p εM j = -(p j) / (d j * t d p εM j.succ)) ∧
      (∀ j : Fin n, w L p j j = p j) ∧
      (∀ (r j : Fin n) (hjr : j.1 < r.1),
        let jNext : Fin n := ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjr) r.is_lt⟩
        w L p j r = w L p jNext r + p j * L r j) ∧
      ∀ (r j : Fin n) (hjr : j.1 < r.1),
        let jNext : Fin n := ⟨j.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjr) r.is_lt⟩
        barL L d p εM r j = L r j + beta d p εM j * w L p jNext r := by
  refine ⟨tLast_eq d p εM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact tStep_eq d p εM j
  · intro j
    exact barD_apply d p εM j
  · intro j
    exact beta_apply d p εM j
  · intro j
    exact w_diag L p j
  · intro r j hjr
    exact w_step L p r j hjr
  · intro r j hjr
    exact barL_apply L d p εM r j hjr

end Matrix.CholeskyDowndate
