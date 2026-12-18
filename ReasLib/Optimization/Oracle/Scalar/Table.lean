/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Oracle.Scalar.Bands
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A closed family of intervals for exact scalar queries

The starting frame and the ten auxiliary frames are given with rational
parameters. Each row certifies two terminal lines, one immediate cut at
either end and at most two central intervals with a common reply. No
numerical approximation enters these checks.
-/

@[expose] public section

noncomputable section

namespace ValueAdversary.Scalar

open Frame

def rate : ℝ := 46/125

def start : Frame := ⟨8, 8, 1, by norm_num, by norm_num, by norm_num⟩
private def f1 : Frame := ⟨13/2, 40/3, 3/8, by norm_num, by norm_num, by norm_num⟩
private def f2 : Frame := ⟨19/2, 32/3, 3/8, by norm_num, by norm_num, by norm_num⟩
private def f3 : Frame := ⟨13/2, 20, 1/4, by norm_num, by norm_num, by norm_num⟩
private def f4 : Frame := ⟨13/2, 40/7, 7/8, by norm_num, by norm_num, by norm_num⟩
private def f5 : Frame := ⟨17/2, 36/5, 5/8, by norm_num, by norm_num, by norm_num⟩
private def f6 : Frame := ⟨6, 22/3, 3/4, by norm_num, by norm_num, by norm_num⟩
private def f7 : Frame := ⟨18, 14, 1/4, by norm_num, by norm_num, by norm_num⟩
def interior : Frame := ⟨7, 5, 1, by norm_num, by norm_num, by norm_num⟩
private def f9 : Frame := ⟨21, 32, 1/8, by norm_num, by norm_num, by norm_num⟩
private def f10 : Frame := ⟨9/2, 50/3, 3/4, by norm_num, by norm_num, by norm_num⟩

private inductive Cases : Frame → Prop where
  | start : Cases start
  | f1 : Cases f1
  | f2 : Cases f2
  | f3 : Cases f3
  | f4 : Cases f4
  | f5 : Cases f5
  | f6 : Cases f6
  | f7 : Cases f7
  | interior : Cases interior
  | f9 : Cases f9
  | f10 : Cases f10

private theorem check_start : Covered Cases rate start := by
  refine cover 0 (1/2) 2 (1/2) 2 (-1) 2 ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, start, Frame.flip]
  · constructor <;> norm_num [rate, start, Frame.flip]
  · refine single (t := f2) (Or.inl Cases.f2) 2 ?_ ?_
    · constructor <;> norm_num [rate, start, f2, Frame.flip]
    · norm_num [rate, start, f2, Frame.flip]
  · refine single (t := f2) (Or.inl Cases.f2) 3 ?_ ?_
    · constructor <;> norm_num [rate, start, f2, Frame.flip]
    · norm_num [rate, start, f2, Frame.flip]
  · refine band (t := f1) (u := f7) (by norm_num [rate]) (Or.inl Cases.f1) (Or.inl Cases.f7) ?_
    constructor <;> norm_num [rate, start, f1, f7, Frame.flip, cap, need, min_def]

private theorem check_f1 : Covered Cases rate f1 := by
  refine cover 4 (1/3) 0 (1/2) (7/2) (3/5) 4 ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, f1, Frame.flip]
  · constructor <;> norm_num [rate, f1, Frame.flip]
  · refine single (t := f2) (Or.inl Cases.f2) 0 ?_ ?_
    · constructor <;> norm_num [rate, f1, f2, Frame.flip]
    · norm_num [rate, f1, f2, Frame.flip]
  · refine single (t := f4) (Or.inl Cases.f4) (142/61) ?_ ?_
    · constructor <;> norm_num [rate, f1, f4, Frame.flip]
    · norm_num [rate, f1, f4, Frame.flip]
  · refine Band.join (m := 2) ?_ ?_
    · refine band (t := f7) (u := interior) (by norm_num [rate]) (Or.inl Cases.f7) (Or.inl Cases.interior) ?_
      constructor <;> norm_num [rate, f1, f7, interior, Frame.flip, cap, need, min_def]
    · refine band (t := f9) (u := f5) (by norm_num [rate]) (Or.inl Cases.f9) (Or.inl Cases.f5) ?_
      constructor <;> norm_num [rate, f1, f9, f5, Frame.flip, cap, need, min_def]

private theorem check_f2 : Covered Cases rate f2 := by
  refine cover 5 (1/3) 0 1 (23/8) (5/6) 4 ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, f2, Frame.flip]
  · constructor <;> norm_num [rate, f2, Frame.flip]
  · refine single (t := f2) (Or.inl Cases.f2) 0 ?_ ?_
    · constructor <;> norm_num [rate, f2, Frame.flip]
    · norm_num [rate, f2, Frame.flip]
  · refine single (t := f6.flip) (Or.inr ⟨_, Cases.f6, rfl⟩) (63/32) ?_ ?_
    · constructor <;> norm_num [rate, f2, f6, Frame.flip]
    · norm_num [rate, f2, f6, Frame.flip]
  · refine Band.join (m := 2) ?_ ?_
    · refine band (t := f7) (u := f10.flip) (by norm_num [rate]) (Or.inl Cases.f7) (Or.inr ⟨_, Cases.f10, rfl⟩) ?_
      constructor <;> norm_num [rate, f2, f7, f10, Frame.flip, cap, need, min_def]
    · refine band (t := f9) (u := interior) (by norm_num [rate]) (Or.inl Cases.f9) (Or.inl Cases.interior) ?_
      constructor <;> norm_num [rate, f2, f9, interior, Frame.flip, cap, need, min_def]

private theorem check_f3 : Covered Cases rate f3 := by
  refine cover 6 (1/4) 0 (1/2) (7/2) (7/3) (15/2) ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, f3, Frame.flip]
  · constructor <;> norm_num [rate, f3, Frame.flip]
  · refine single (t := f3) (Or.inl Cases.f3) 0 ?_ ?_
    · constructor <;> norm_num [rate, f3, Frame.flip]
    · norm_num [rate, f3, Frame.flip]
  · refine single (t := interior) (Or.inl Cases.interior) (143/59) ?_ ?_
    · constructor <;> norm_num [rate, f3, interior, Frame.flip]
    · norm_num [rate, f3, interior, Frame.flip]
  · refine band (t := f9) (u := f4) (by norm_num [rate]) (Or.inl Cases.f9) (Or.inl Cases.f4) ?_
    constructor <;> norm_num [rate, f3, f9, f4, Frame.flip, cap, need, min_def]

private theorem check_f4 : Covered Cases rate f4 := by
  refine cover (4/7) (1/2) (10/7) (2/5) 3 (-23/24) (9/5) ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, f4, Frame.flip]
  · constructor <;> norm_num [rate, f4, Frame.flip]
  · refine single (t := f5) (Or.inl Cases.f5) (6/7) ?_ ?_
    · constructor <;> norm_num [rate, f4, f5, Frame.flip]
    · norm_num [rate, f4, f5, Frame.flip]
  · refine single (t := f5) (Or.inl Cases.f5) (29/16) ?_ ?_
    · constructor <;> norm_num [rate, f4, f5, Frame.flip]
    · norm_num [rate, f4, f5, Frame.flip]
  · refine band (t := f7) (u := f2) (by norm_num [rate]) (Or.inl Cases.f7) (Or.inl Cases.f2) ?_
    constructor <;> norm_num [rate, f4, f7, f2, Frame.flip, cap, need, min_def]

private theorem check_f5 : Covered Cases rate f5 := by
  refine cover 2 (1/2) 0 (1/2) (7/2) (-1/4) (8/3) ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, f5, Frame.flip]
  · constructor <;> norm_num [rate, f5, Frame.flip]
  · refine single (t := f2) (Or.inl Cases.f2) (9/7) ?_ ?_
    · constructor <;> norm_num [rate, f5, f2, Frame.flip]
    · norm_num [rate, f5, f2, Frame.flip]
  · refine single (t := f4) (Or.inl Cases.f4) 2 ?_ ?_
    · constructor <;> norm_num [rate, f5, f4, Frame.flip]
    · norm_num [rate, f5, f4, Frame.flip]
  · refine band (t := f7) (u := f5) (by norm_num [rate]) (Or.inl Cases.f7) (Or.inl Cases.f5) ?_
    constructor <;> norm_num [rate, f5, f7, Frame.flip, cap, need, min_def]

private theorem check_f6 : Covered Cases rate f6 := by
  refine cover (2/3) (2/5) (11/6) (1/2) (5/2) (-1) 2 ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, f6, Frame.flip]
  · constructor <;> norm_num [rate, f6, Frame.flip]
  · refine single (t := f2) (Or.inl Cases.f2) 2 ?_ ?_
    · constructor <;> norm_num [rate, f6, f2, Frame.flip]
    · norm_num [rate, f6, f2, Frame.flip]
  · refine single (t := f5) (Or.inl Cases.f5) (19/10) ?_ ?_
    · constructor <;> norm_num [rate, f6, f5, Frame.flip]
    · norm_num [rate, f6, f5, Frame.flip]
  · refine band (t := f7) (u := f2) (by norm_num [rate]) (Or.inl Cases.f7) (Or.inl Cases.f2) ?_
    constructor <;> norm_num [rate, f6, f7, f2, Frame.flip, cap, need, min_def]

private theorem check_f7 : Covered Cases rate f7 := by
  refine cover 8 (1/4) 0 1 3 (14/5) (16/3) ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, f7, Frame.flip]
  · constructor <;> norm_num [rate, f7, Frame.flip]
  · refine single (t := f7) (Or.inl Cases.f7) 0 ?_ ?_
    · constructor <;> norm_num [rate, f7, Frame.flip]
    · norm_num [rate, f7, Frame.flip]
  · refine single (t := f1.flip) (Or.inr ⟨_, Cases.f1, rfl⟩) (8/5) ?_ ?_
    · constructor <;> norm_num [rate, f7, f1, Frame.flip]
    · norm_num [rate, f7, f1, Frame.flip]
  · refine band (t := f9) (u := f10.flip) (by norm_num [rate]) (Or.inl Cases.f9) (Or.inr ⟨_, Cases.f10, rfl⟩) ?_
    constructor <;> norm_num [rate, f7, f9, f10, Frame.flip, cap, need, min_def]

private theorem check_f8 : Covered Cases rate interior := by
  refine cover (1/2) (1/2) (3/2) (1/3) (7/2) (-11/10) (3/2) ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, interior, Frame.flip]
  · constructor <;> norm_num [rate, interior, Frame.flip]
  · refine single (t := f5) (Or.inl Cases.f5) (15/13) ?_ ?_
    · constructor <;> norm_num [rate, interior, f5, Frame.flip]
    · norm_num [rate, interior, f5, Frame.flip]
  · refine single (t := f5) (Or.inl Cases.f5) (8/5) ?_ ?_
    · constructor <;> norm_num [rate, interior, f5, Frame.flip]
    · norm_num [rate, interior, f5, Frame.flip]
  · refine band (t := f7) (u := f2) (by norm_num [rate]) (Or.inl Cases.f7) (Or.inl Cases.f2) ?_
    constructor <;> norm_num [rate, interior, f7, f2, Frame.flip, cap, need, min_def]

private theorem check_f9 : Covered Cases rate f9 := by
  refine cover 18 (1/8) 0 1 4 (1502/125) (1472/125) ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, f9, Frame.flip]
  · constructor <;> norm_num [rate, f9, Frame.flip]
  · refine single (t := f9) (Or.inl Cases.f9) 0 ?_ ?_
    · constructor <;> norm_num [rate, f9, Frame.flip]
    · norm_num [rate, f9, Frame.flip]
  · refine single (t := f3.flip) (Or.inr ⟨_, Cases.f3, rfl⟩) (21/10) ?_ ?_
    · constructor <;> norm_num [rate, f9, f3, Frame.flip]
    · norm_num [rate, f9, f3, Frame.flip]
  · intro x h₁ h₂
    exfalso
    linarith

private theorem check_f10 : Covered Cases rate f10 := by
  refine cover (-1) (1/3) 4 1 (1/2) (-5/3) (26/19) ?_ ?_ ?_ ?_ ?_
  · constructor <;> norm_num [rate, f10, Frame.flip]
  · constructor <;> norm_num [rate, f10, Frame.flip]
  · refine single (t := f5) (Or.inl Cases.f5) (41/32) ?_ ?_
    · constructor <;> norm_num [rate, f10, f5, Frame.flip]
    · norm_num [rate, f10, f5, Frame.flip]
  · refine single (t := f5) (Or.inl Cases.f5) (7/5) ?_ ?_
    · constructor <;> norm_num [rate, f10, f5, Frame.flip]
    · norm_num [rate, f10, f5, Frame.flip]
  · refine band (t := f2) (u := f7) (by norm_num [rate]) (Or.inl Cases.f2) (Or.inl Cases.f7) ?_
    constructor <;> norm_num [rate, f10, f2, f7, Frame.flip, cap, need, min_def]

private theorem cases_covered : ∀ s, Cases s → Covered Cases rate s := by
  intro s hs
  cases hs with
  | start => exact check_start
  | f1 => exact check_f1
  | f2 => exact check_f2
  | f3 => exact check_f3
  | f4 => exact check_f4
  | f5 => exact check_f5
  | f6 => exact check_f6
  | f7 => exact check_f7
  | interior => exact check_f8
  | f9 => exact check_f9
  | f10 => exact check_f10

/-- The centered starting interval with the normalization of the textbook bound. -/
theorem start_hard (n : ℕ) : start.Hard rate n :=
  hard_of_covered cases_covered Cases.start n

/-- The asymmetric interval has length twelve with both slopes of magnitude
one. Translating it saves a factor of four thirds in the initial scaling. -/
theorem interior_hard (n : ℕ) : interior.Hard rate n :=
  hard_of_covered cases_covered Cases.interior n

end ValueAdversary.Scalar
