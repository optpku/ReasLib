/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.List.GetD
public import ReasLib.Optimization.Algorithms.ADMM.Period48.FractionFree
public import ReasLib.Optimization.Algorithms.ADMM.Period48.PivotData
import ReasLib.Data.List.OfFn

/-!
# Fraction-free elimination using certified leading rows

Once the first 48 midpoint rows have been certified, their frozen
entries give the coefficients for a recurrence on the remaining
entries. The module proves that this recurrence reproduces the
full matrix elimination through step 48.

The same recurrence checks explicit lists of row entries one step
at a time. Each entry stops changing as soon as its row or column
reaches its pivot position.
-/

@[expose] public section

namespace ConsensusADMM.Period48.FractionFree

/-- Previously certified leading rows supply every elimination coefficient. -/
theorem runFromAt_coefficient
    (hrows : ∀ (k : Fin 48) (j : Fin 96),
      (runFromAt 0 j0 48).1 ⟨k.val, by omega⟩ j = stageMid ⟨k.val, by omega⟩ j)
    (n k : ℕ) (hn : n ≤ 48) (hk : k < 48) (hkn : k ≤ n) (j : Fin 96) :
    (runFromAt 0 j0 n).1 ⟨k, by omega⟩ j = stageMid ⟨k, by omega⟩ j := by
  exact (runFromAt_entry_frozen n 48 hn (by omega) ⟨k, by omega⟩ j
    (Or.inl hkn)).trans (hrows ⟨k, hk⟩ j)

/-- The remaining block evolves using the already recorded leading rows. -/
def tailEntry : ℕ → ℕ → ℕ → ℤ
  | 0, i, j => j0 (Fin.ofNat 96 i) (Fin.ofNat 96 j)
  | n + 1, i, j =>
    if n < i ∧ n < j then
      (stageMid (Fin.ofNat 96 n) (Fin.ofNat 96 n) * tailEntry n i j -
        stageMid (Fin.ofNat 96 n) (Fin.ofNat 96 i) *
          stageMid (Fin.ofNat 96 n) (Fin.ofNat 96 j)) /
        (if n = 0 then 1 else stageMid (Fin.ofNat 96 (n - 1)) (Fin.ofNat 96 (n - 1)))
    else tailEntry n i j

/-- One elimination step on an explicit 96-column integer certificate row, using
the recorded midpoint coefficients and zero-defaulted lookups in the supplied row.
Evaluating the step does not unfold earlier stages. -/
def tailRowStep (n i : ℕ) (row : List ℤ) : List ℤ :=
  List.ofFn fun j : Fin 96 =>
    if n < i ∧ n < j.val then
      (stageMid (Fin.ofNat 96 n) (Fin.ofNat 96 n) * row.getD j.val 0 -
        stageMid (Fin.ofNat 96 n) (Fin.ofNat 96 i) *
          stageMid (Fin.ofNat 96 n) j) /
        (if n = 0 then 1 else stageMid (Fin.ofNat 96 (n - 1)) (Fin.ofNat 96 (n - 1)))
    else row.getD j.val 0

/-- If `row` tabulates the stage-`n` entries of row `i` and one explicit elimination
step sends `row` to `next`, then `next` tabulates the stage-`n + 1` entries. -/
theorem tailRow_succ_of_step (n i : ℕ) (row next : List ℤ)
    (hrow : List.ofFn (fun j : Fin 96 => tailEntry n i j.val) = row)
    (hstep : tailRowStep n i row = next) :
    List.ofFn (fun j : Fin 96 => tailEntry (n + 1) i j.val) = next := by
  rw [← hstep, ← hrow]
  unfold tailRowStep
  congr 1
  funext j
  simp only [tailEntry, List.getD_ofFn_fin, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]

/-- Before stage forty-eight, zipping an already certified trailing row with the
midpoint pivot row using the recorded integer coefficients certifies the next
trailing row without recomputing earlier stages. -/
theorem tailTrailingRow_succ (n i : ℕ) (hn : n < 48) (hi : 48 ≤ i)
    (row right next : List ℤ) (p a d : ℤ)
    (hrow : List.ofFn (fun j : Fin 48 => tailEntry n i (j.val + 48)) = row)
    (hp : stageMid (Fin.ofNat 96 n) (Fin.ofNat 96 n) = p)
    (ha : stageMid (Fin.ofNat 96 n) (Fin.ofNat 96 i) = a)
    (hd : (if n = 0 then 1 else
      stageMid (Fin.ofNat 96 (n - 1)) (Fin.ofNat 96 (n - 1))) = d)
    (hright : List.ofFn (fun j : Fin 48 =>
      stageMid (Fin.ofNat 96 n) (Fin.ofNat 96 (j.val + 48))) = right)
    (hstep : List.zipWith (fun x b => (p * x - a * b) / d) row right = next) :
    List.ofFn (fun j : Fin 48 => tailEntry (n + 1) i (j.val + 48)) = next := by
  rw [← hstep, ← hrow, ← hright, List.zipWith_ofFn]
  congr 1
  funext j
  have hij : n < i ∧ n < j.val + 48 := by omega
  simp only [tailEntry, ite_eq_left hij, hp, ha, hd]

/-- If the first forty-eight rows agree with the recorded midpoint, the recurrence
with recorded coefficients agrees entrywise with the elimination run through stage forty-eight. -/
theorem tailEntry_eq_runFromAt
    (hrows : ∀ (k : Fin 48) (j : Fin 96),
      (runFromAt 0 j0 48).1 ⟨k.val, by omega⟩ j = stageMid ⟨k.val, by omega⟩ j)
    (n : ℕ) (hn : n ≤ 48) (i j : Fin 96) :
    tailEntry n i.val j.val = (runFromAt 0 j0 n).1 i j := by
  induction n generalizing i j with
  | zero => simp [tailEntry, runFromAt, Fin.ofNat_eq_cast]
  | succ n ih =>
    have hn48 : n < 48 := by omega
    have hn96 : n < 96 := by omega
    have hpk : Fin.ofNat 96 n = (⟨n, hn96⟩ : Fin 96) := by
      apply Fin.ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt hn96]
    have hcoef (j : Fin 96) := runFromAt_coefficient hrows n n (by omega) hn48 le_rfl j
    have hprev : (if n = 0 then 1 else
        (runFromAt 0 j0 n).1 (Fin.ofNat 96 (n - 1)) (Fin.ofNat 96 (n - 1))) =
        (if n = 0 then 1 else stageMid (Fin.ofNat 96 (n - 1)) (Fin.ofNat 96 (n - 1))) := by
      split_ifs with hzero
      · rfl
      · have hp : n - 1 < 96 := by omega
        have heq : Fin.ofNat 96 (n - 1) = (⟨n - 1, hp⟩ : Fin 96) := by
          apply Fin.ext
          simp [Fin.ofNat, Nat.mod_eq_of_lt hp]
        rw [heq]
        exact runFromAt_coefficient hrows n (n - 1) (by omega) (by omega) (by omega) _
    have hi : Fin.ofNat 96 i.val = i := by simp [Fin.ofNat_eq_cast]
    have hj : Fin.ofNat 96 j.val = j := by simp [Fin.ofNat_eq_cast]
    simp only [tailEntry, runFromAt, Nat.add_zero, bareissStep]
    simp only [ih (by omega) i j, hprev, hi, hj, hpk]
    simp only [runFromAt_symm n i ⟨n, hn96⟩, hcoef i, hcoef j, hcoef ⟨n, hn96⟩]
    rfl

/-- Frozen positions require no further tail updates. -/
theorem tailEntry_min (n i j : ℕ) :
    tailEntry n i j = tailEntry (min n (min i j)) i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : n + 1 ≤ min i j
    · rw [Nat.min_eq_left h]
    · have hle : min i j ≤ n := by omega
      have hnot : ¬ (n < i ∧ n < j) := by omega
      have hstep : tailEntry (n + 1) i j = tailEntry n i j := by
        simp only [tailEntry, hnot, ite_false]
      rw [hstep, ih, Nat.min_eq_right hle,
        Nat.min_eq_right (show min i j ≤ n + 1 by omega)]

/-- If the first forty-eight rows agree with the recorded midpoint, every entry through
stage forty-eight is given by the recorded-coefficient recurrence stopped at the minimum
of the stage and the two coordinate indices. -/
theorem runFromAt_fst_eq_tail_min
    (hrows : ∀ (k : Fin 48) (j : Fin 96),
      (runFromAt 0 j0 48).1 ⟨k.val, by omega⟩ j = stageMid ⟨k.val, by omega⟩ j)
    (n : ℕ) (hn : n ≤ 48) : (runFromAt 0 j0 n).1 = fun i j ↦
      tailEntry (min n (min i.val j.val)) i.val j.val := by
  ext i j
  rw [← tailEntry_eq_runFromAt hrows n hn i j]
  exact tailEntry_min n i.val j.val

end ConsensusADMM.Period48.FractionFree
