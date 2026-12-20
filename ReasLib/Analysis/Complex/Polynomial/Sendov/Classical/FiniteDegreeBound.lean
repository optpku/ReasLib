/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Defs
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.DegreeFive
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.DegreeSix
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.LowDegreeBounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees8To9
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees12To13
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PackedBatchBounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees18To20
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.EvenMomentBounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.FiniteRangeBounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PackedDegreeBounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.EvenDegreeBounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees28To29
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees30To31
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.FiniteRange
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees34To35
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degree36To37
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degree42To43
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.PackedBounds
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees52To53
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees54To55
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees56To58
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees58To60
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees60To63
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees64To69
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees70To79
import ReasLib.Analysis.Complex.Polynomial.Sendov.Classical.Degrees80To100
import Lean.Elab.Tactic.Omega

/-!
# The classical Sendov bound in finite degrees

The strict bound for degrees 5 through 100 combines individual proofs at degrees 5 and 7
with Bernstein certificates that each cover an entire batch of the remaining degrees.
The strict bound and the corresponding infeasibility statement are also given through degree 97.
-/

public section

namespace Sendov.Classical

variable {α : ℝ}

/-- For degrees `5 ≤ n ≤ 100` and real parameters `0 ≤ α ≤ 17`, the feasibility condition
`c n α ^ 2 ≤ A n α` implies that the classical Sendov bound `R n α` is strictly less than one. -/
theorem finite_range_le_100 {n : ℕ} (h0 : 5 ≤ n) (h1 : n ≤ 100)
    (hα : 0 ≤ α) (hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) : R n α < 1 := by
  -- degrees 5..5
  rcases Nat.lt_or_ge n 6 with h | h
  · obtain rfl : n = 5 := by omega
    exact finite_range_five hα hfeas
  -- degrees 6..6
  rcases Nat.lt_or_ge n 7 with h | h
  · exact finite_range_six (by omega) (by omega) hα hα' hfeas
  -- degrees 7..7
  rcases Nat.lt_or_ge n 8 with h | h
  · obtain rfl : n = 7 := by omega
    exact finite_range_seven hα hfeas
  -- degrees 8..9
  rcases Nat.lt_or_ge n 10 with h | h
  · exact finite_range_eight_nine (by omega) (by omega) hα hα' hfeas
  -- degrees 10..11
  rcases Nat.lt_or_ge n 12 with h | h
  · exact finite_range_ten_eleven (by omega) (by omega) hα hα' hfeas
  -- degrees 12..13
  rcases Nat.lt_or_ge n 14 with h | h
  · exact B12_13.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 14..15
  rcases Nat.lt_or_ge n 16 with h | h
  · exact finite_range_fourteen_fifteen (by omega) (by omega) hα hα' hfeas
  -- degrees 16..18
  rcases Nat.lt_or_ge n 19 with h | h
  · exact B16_18.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 19..20
  rcases Nat.lt_or_ge n 21 with h | h
  · exact B18_20.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 21..22
  rcases Nat.lt_or_ge n 23 with h | h
  · exact finite_range_20_to_22 (by omega) (by omega) hα hα' hfeas
  -- degrees 23..24
  rcases Nat.lt_or_ge n 25 with h | h
  · exact B22_24.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 25..26
  rcases Nat.lt_or_ge n 27 with h | h
  · exact finite_range_24_26 (by omega) (by omega) hα hα' hfeas
  -- degrees 27..27
  rcases Nat.lt_or_ge n 28 with h | h
  · exact finite_range_26_27 (by omega) (by omega) hα hα' hfeas
  -- degrees 28..29
  rcases Nat.lt_or_ge n 30 with h | h
  · exact finite_range_28_29 (by omega) (by omega) hα hα' hfeas
  -- degrees 30..31
  rcases Nat.lt_or_ge n 32 with h | h
  · exact B30_31.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 32..33
  rcases Nat.lt_or_ge n 34 with h | h
  · exact B32_33.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 34..35
  rcases Nat.lt_or_ge n 36 with h | h
  · exact finite_range_34_35 (by omega) (by omega) hα hα' hfeas
  -- degrees 36..37
  rcases Nat.lt_or_ge n 38 with h | h
  · exact B36_37.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 38..39
  rcases Nat.lt_or_ge n 40 with h | h
  · exact finite_range_38_39 (by omega) (by omega) hα hα' hfeas
  -- degrees 40..41
  rcases Nat.lt_or_ge n 42 with h | h
  · exact finite_range_40_41 (by omega) (by omega) hα hα' hfeas
  -- degrees 42..43
  rcases Nat.lt_or_ge n 44 with h | h
  · exact finite_range_42_43 (by omega) (by omega) hα hα' hfeas
  -- degrees 44..45
  rcases Nat.lt_or_ge n 46 with h | h
  · exact B44_45.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 46..47
  rcases Nat.lt_or_ge n 48 with h | h
  · exact finite_range_46_47 (by omega) (by omega) hα hα' hfeas
  -- degrees 48..49
  rcases Nat.lt_or_ge n 50 with h | h
  · exact B48_49.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 50..51
  rcases Nat.lt_or_ge n 52 with h | h
  · exact B50_51.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 52..53
  rcases Nat.lt_or_ge n 54 with h | h
  · exact B52_53.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 54..55
  rcases Nat.lt_or_ge n 56 with h | h
  · exact B54_55.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 56..58
  rcases Nat.lt_or_ge n 59 with h | h
  · exact finite_range_56_58 (by omega) (by omega) hα hα' hfeas
  -- degrees 59..60
  rcases Nat.lt_or_ge n 61 with h | h
  · exact finite_range_58_60 (by omega) (by omega) hα hα' hfeas
  -- degrees 61..63
  rcases Nat.lt_or_ge n 64 with h | h
  · exact finite_range_60_63 (by omega) (by omega) hα hα' hfeas
  -- degrees 64..69
  rcases Nat.lt_or_ge n 70 with h | h
  · exact finite_range_64_69 (by omega) (by omega) hα hα' hfeas
  -- degrees 70..79
  rcases Nat.lt_or_ge n 80 with h | h
  · exact B70_79.finite_range (by omega) (by omega) hα hα' hfeas
  -- degrees 80..100
  exact finite_range_80_to_100 (by omega) (by omega) hα hα' hfeas

/-- The classical Sendov bound `R n α` is strictly less than one for degrees `5 ≤ n ≤ 97`
and real parameters `0 ≤ α ≤ 17` satisfying the feasibility condition `c n α ^ 2 ≤ A n α`. -/
theorem finite_range (n : ℕ) (α : ℝ) (hn : 5 ≤ n) (hn' : n ≤ 97)
    (hα : 0 ≤ α) (hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) :
    R n α < 1 :=
  finite_range_le_100 hn (by omega) hα hα' hfeas

/-- For degrees `5 ≤ n ≤ 97` and real parameters `0 ≤ α ≤ 17`, the feasibility condition
`c n α ^ 2 ≤ A n α` and the inequality `1 ≤ R n α` are incompatible. -/
theorem finite_range_contradiction (n : ℕ) (α : ℝ) (hn : 5 ≤ n) (hn' : n ≤ 97)
    (hα : 0 ≤ α) (hα' : α ≤ 17) (hfeas : c n α ^ 2 ≤ A n α) (hstat : 1 ≤ R n α) :
    False :=
  absurd hstat (not_le.2 (finite_range n α hn hn' hα hα' hfeas))

end Sendov.Classical
