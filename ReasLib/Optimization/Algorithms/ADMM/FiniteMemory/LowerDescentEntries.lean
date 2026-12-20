/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-!
# Rational descent matrix entries at the lower endpoint

This module gives exact entry formulas for the descent matrix and the
factors in its rational decomposition for the lower endpoint of the
memory-eight ADMM certificate. The formulas reduce finite matrix checks
to arithmetic on explicit rational numbers.
-/

@[expose] public section

set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "The rational entry of the lower-endpoint descent matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "The rational entry of the lower-endpoint descent lower factor at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "The rational pivot of the lower-endpoint descent candidate at `{row}`."

/-- In `Fin 1`, the constructor at index `0` with a bound proof equals the numeral `0`. -/
@[simp] theorem finMk1_0 (h : 0 < 1) : (⟨0, h⟩ : Fin 1) = 0 := rfl

/-- The successor of `0` in `Fin 1` is `1` in `Fin 2`. -/
@[simp] theorem finSucc1_0 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl

/-- In `Fin 2`, the constructor at index `0` with a bound proof equals the numeral `0`. -/
@[simp] theorem finMk2_0 (h : 0 < 2) : (⟨0, h⟩ : Fin 2) = 0 := rfl

/-- The successor of `0` in `Fin 2` is `1` in `Fin 3`. -/
@[simp] theorem finSucc2_0 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl

/-- In `Fin 2`, the constructor at index `1` with a bound proof equals the numeral `1`. -/
@[simp] theorem finMk2_1 (h : 1 < 2) : (⟨1, h⟩ : Fin 2) = 1 := rfl

/-- The successor of `1` in `Fin 2` is `2` in `Fin 3`. -/
@[simp] theorem finSucc2_1 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl

/-- In `Fin 3`, the constructor at index `0` with a bound proof equals the numeral `0`. -/
@[simp] theorem finMk3_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl

/-- The successor of `0` in `Fin 3` is `1` in `Fin 4`. -/
@[simp] theorem finSucc3_0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl

/-- In `Fin 3`, the constructor at index `1` with a bound proof equals the numeral `1`. -/
@[simp] theorem finMk3_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl

/-- The successor of `1` in `Fin 3` is `2` in `Fin 4`. -/
@[simp] theorem finSucc3_1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl

/-- In `Fin 3`, the constructor at index `2` with a bound proof equals the numeral `2`. -/
@[simp] theorem finMk3_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

/-- The successor of `2` in `Fin 3` is `3` in `Fin 4`. -/
@[simp] theorem finSucc3_2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl

/-- In `Fin 4`, the constructor at index `0` with a bound proof equals the numeral `0`. -/
@[simp] theorem finMk4_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl

/-- The successor of `0` in `Fin 4` is `1` in `Fin 5`. -/
@[simp] theorem finSucc4_0 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := rfl

/-- In `Fin 4`, the constructor at index `1` with a bound proof equals the numeral `1`. -/
@[simp] theorem finMk4_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl

/-- The successor of `1` in `Fin 4` is `2` in `Fin 5`. -/
@[simp] theorem finSucc4_1 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := rfl

/-- In `Fin 4`, the constructor at index `2` with a bound proof equals the numeral `2`. -/
@[simp] theorem finMk4_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl

/-- The successor of `2` in `Fin 4` is `3` in `Fin 5`. -/
@[simp] theorem finSucc4_2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl

/-- In `Fin 4`, the constructor at index `3` with a bound proof equals the numeral `3`. -/
@[simp] theorem finMk4_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

/-- The successor of `3` in `Fin 4` is `4` in `Fin 5`. -/
@[simp] theorem finSucc4_3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl

/-- In `Fin 5`, the constructor at index `0` with a bound proof equals the numeral `0`. -/
@[simp] theorem finMk5_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl

/-- The successor of `0` in `Fin 5` is `1` in `Fin 6`. -/
@[simp] theorem finSucc5_0 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := rfl

/-- In `Fin 5`, the constructor at index `1` with a bound proof equals the numeral `1`. -/
@[simp] theorem finMk5_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl

/-- The successor of `1` in `Fin 5` is `2` in `Fin 6`. -/
@[simp] theorem finSucc5_1 : Fin.succ (1 : Fin 5) = (2 : Fin 6) := rfl

/-- In `Fin 5`, the constructor at index `2` with a bound proof equals the numeral `2`. -/
@[simp] theorem finMk5_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl

/-- The successor of `2` in `Fin 5` is `3` in `Fin 6`. -/
@[simp] theorem finSucc5_2 : Fin.succ (2 : Fin 5) = (3 : Fin 6) := rfl

/-- In `Fin 5`, the constructor at index `3` with a bound proof equals the numeral `3`. -/
@[simp] theorem finMk5_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl

/-- The successor of `3` in `Fin 5` is `4` in `Fin 6`. -/
@[simp] theorem finSucc5_3 : Fin.succ (3 : Fin 5) = (4 : Fin 6) := rfl

/-- In `Fin 5`, the constructor at index `4` with a bound proof equals the numeral `4`. -/
@[simp] theorem finMk5_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl

/-- The successor of `4` in `Fin 5` is `5` in `Fin 6`. -/
@[simp] theorem finSucc5_4 : Fin.succ (4 : Fin 5) = (5 : Fin 6) := rfl

/-- In `Fin 6`, the constructor at index `0` with a bound proof equals the numeral `0`. -/
@[simp] theorem finMk6_0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl

/-- The successor of `0` in `Fin 6` is `1` in `Fin 7`. -/
@[simp] theorem finSucc6_0 : Fin.succ (0 : Fin 6) = (1 : Fin 7) := rfl

/-- In `Fin 6`, the constructor at index `1` with a bound proof equals the numeral `1`. -/
@[simp] theorem finMk6_1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl

/-- The successor of `1` in `Fin 6` is `2` in `Fin 7`. -/
@[simp] theorem finSucc6_1 : Fin.succ (1 : Fin 6) = (2 : Fin 7) := rfl

/-- In `Fin 6`, the constructor at index `2` with a bound proof equals the numeral `2`. -/
@[simp] theorem finMk6_2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl

/-- The successor of `2` in `Fin 6` is `3` in `Fin 7`. -/
@[simp] theorem finSucc6_2 : Fin.succ (2 : Fin 6) = (3 : Fin 7) := rfl

/-- In `Fin 6`, the constructor at index `3` with a bound proof equals the numeral `3`. -/
@[simp] theorem finMk6_3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl

/-- The successor of `3` in `Fin 6` is `4` in `Fin 7`. -/
@[simp] theorem finSucc6_3 : Fin.succ (3 : Fin 6) = (4 : Fin 7) := rfl

/-- In `Fin 6`, the constructor at index `4` with a bound proof equals the numeral `4`. -/
@[simp] theorem finMk6_4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl

/-- The successor of `4` in `Fin 6` is `5` in `Fin 7`. -/
@[simp] theorem finSucc6_4 : Fin.succ (4 : Fin 6) = (5 : Fin 7) := rfl

/-- In `Fin 6`, the constructor at index `5` with a bound proof equals the numeral `5`. -/
@[simp] theorem finMk6_5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

/-- The successor of `5` in `Fin 6` is `6` in `Fin 7`. -/
@[simp] theorem finSucc6_5 : Fin.succ (5 : Fin 6) = (6 : Fin 7) := rfl

/-- In `Fin 7`, the constructor at index `0` with a bound proof equals the numeral `0`. -/
@[simp] theorem finMk7_0 (h : 0 < 7) : (⟨0, h⟩ : Fin 7) = 0 := rfl

/-- The successor of `0` in `Fin 7` is `1` in `Fin 8`. -/
@[simp] theorem finSucc7_0 : Fin.succ (0 : Fin 7) = (1 : Fin 8) := rfl

/-- In `Fin 7`, the constructor at index `1` with a bound proof equals the numeral `1`. -/
@[simp] theorem finMk7_1 (h : 1 < 7) : (⟨1, h⟩ : Fin 7) = 1 := rfl

/-- The successor of `1` in `Fin 7` is `2` in `Fin 8`. -/
@[simp] theorem finSucc7_1 : Fin.succ (1 : Fin 7) = (2 : Fin 8) := rfl

/-- In `Fin 7`, the constructor at index `2` with a bound proof equals the numeral `2`. -/
@[simp] theorem finMk7_2 (h : 2 < 7) : (⟨2, h⟩ : Fin 7) = 2 := rfl

/-- The successor of `2` in `Fin 7` is `3` in `Fin 8`. -/
@[simp] theorem finSucc7_2 : Fin.succ (2 : Fin 7) = (3 : Fin 8) := rfl

/-- In `Fin 7`, the constructor at index `3` with a bound proof equals the numeral `3`. -/
@[simp] theorem finMk7_3 (h : 3 < 7) : (⟨3, h⟩ : Fin 7) = 3 := rfl

/-- The successor of `3` in `Fin 7` is `4` in `Fin 8`. -/
@[simp] theorem finSucc7_3 : Fin.succ (3 : Fin 7) = (4 : Fin 8) := rfl

/-- In `Fin 7`, the constructor at index `4` with a bound proof equals the numeral `4`. -/
@[simp] theorem finMk7_4 (h : 4 < 7) : (⟨4, h⟩ : Fin 7) = 4 := rfl

/-- The successor of `4` in `Fin 7` is `5` in `Fin 8`. -/
@[simp] theorem finSucc7_4 : Fin.succ (4 : Fin 7) = (5 : Fin 8) := rfl

/-- In `Fin 7`, the constructor at index `5` with a bound proof equals the numeral `5`. -/
@[simp] theorem finMk7_5 (h : 5 < 7) : (⟨5, h⟩ : Fin 7) = 5 := rfl

/-- The successor of `5` in `Fin 7` is `6` in `Fin 8`. -/
@[simp] theorem finSucc7_5 : Fin.succ (5 : Fin 7) = (6 : Fin 8) := rfl

/-- In `Fin 7`, the constructor at index `6` with a bound proof equals the numeral `6`. -/
@[simp] theorem finMk7_6 (h : 6 < 7) : (⟨6, h⟩ : Fin 7) = 6 := rfl

/-- The successor of `6` in `Fin 7` is `7` in `Fin 8`. -/
@[simp] theorem finSucc7_6 : Fin.succ (6 : Fin 7) = (7 : Fin 8) := rfl

/-- In `Fin 8`, the constructor at index `0` with a bound proof equals the numeral `0`. -/
@[simp] theorem finMk8_0 (h : 0 < 8) : (⟨0, h⟩ : Fin 8) = 0 := rfl

/-- The successor of `0` in `Fin 8` is `1` in `Fin 9`. -/
@[simp] theorem finSucc8_0 : Fin.succ (0 : Fin 8) = (1 : Fin 9) := rfl

/-- In `Fin 8`, the constructor at index `1` with a bound proof equals the numeral `1`. -/
@[simp] theorem finMk8_1 (h : 1 < 8) : (⟨1, h⟩ : Fin 8) = 1 := rfl

/-- The successor of `1` in `Fin 8` is `2` in `Fin 9`. -/
@[simp] theorem finSucc8_1 : Fin.succ (1 : Fin 8) = (2 : Fin 9) := rfl

/-- In `Fin 8`, the constructor at index `2` with a bound proof equals the numeral `2`. -/
@[simp] theorem finMk8_2 (h : 2 < 8) : (⟨2, h⟩ : Fin 8) = 2 := rfl

/-- The successor of `2` in `Fin 8` is `3` in `Fin 9`. -/
@[simp] theorem finSucc8_2 : Fin.succ (2 : Fin 8) = (3 : Fin 9) := rfl

/-- In `Fin 8`, the constructor at index `3` with a bound proof equals the numeral `3`. -/
@[simp] theorem finMk8_3 (h : 3 < 8) : (⟨3, h⟩ : Fin 8) = 3 := rfl

/-- The successor of `3` in `Fin 8` is `4` in `Fin 9`. -/
@[simp] theorem finSucc8_3 : Fin.succ (3 : Fin 8) = (4 : Fin 9) := rfl

/-- In `Fin 8`, the constructor at index `4` with a bound proof equals the numeral `4`. -/
@[simp] theorem finMk8_4 (h : 4 < 8) : (⟨4, h⟩ : Fin 8) = 4 := rfl

/-- The successor of `4` in `Fin 8` is `5` in `Fin 9`. -/
@[simp] theorem finSucc8_4 : Fin.succ (4 : Fin 8) = (5 : Fin 9) := rfl

/-- In `Fin 8`, the constructor at index `5` with a bound proof equals the numeral `5`. -/
@[simp] theorem finMk8_5 (h : 5 < 8) : (⟨5, h⟩ : Fin 8) = 5 := rfl

/-- The successor of `5` in `Fin 8` is `6` in `Fin 9`. -/
@[simp] theorem finSucc8_5 : Fin.succ (5 : Fin 8) = (6 : Fin 9) := rfl

/-- In `Fin 8`, the constructor at index `6` with a bound proof equals the numeral `6`. -/
@[simp] theorem finMk8_6 (h : 6 < 8) : (⟨6, h⟩ : Fin 8) = 6 := rfl

/-- The successor of `6` in `Fin 8` is `7` in `Fin 9`. -/
@[simp] theorem finSucc8_6 : Fin.succ (6 : Fin 8) = (7 : Fin 9) := rfl

/-- In `Fin 8`, the constructor at index `7` with a bound proof equals the numeral `7`. -/
@[simp] theorem finMk8_7 (h : 7 < 8) : (⟨7, h⟩ : Fin 8) = 7 := rfl

/-- The successor of `7` in `Fin 8` is `8` in `Fin 9`. -/
@[simp] theorem finSucc8_7 : Fin.succ (7 : Fin 8) = (8 : Fin 9) := rfl

/-- In `Fin 9`, the constructor at index `0` with a bound proof equals the numeral `0`. -/
@[simp] theorem finMk9_0 (h : 0 < 9) : (⟨0, h⟩ : Fin 9) = 0 := rfl

/-- In `Fin 9`, the constructor at index `1` with a bound proof equals the numeral `1`. -/
@[simp] theorem finMk9_1 (h : 1 < 9) : (⟨1, h⟩ : Fin 9) = 1 := rfl

/-- In `Fin 9`, the constructor at index `2` with a bound proof equals the numeral `2`. -/
@[simp] theorem finMk9_2 (h : 2 < 9) : (⟨2, h⟩ : Fin 9) = 2 := rfl

/-- In `Fin 9`, the constructor at index `3` with a bound proof equals the numeral `3`. -/
@[simp] theorem finMk9_3 (h : 3 < 9) : (⟨3, h⟩ : Fin 9) = 3 := rfl

/-- In `Fin 9`, the constructor at index `4` with a bound proof equals the numeral `4`. -/
@[simp] theorem finMk9_4 (h : 4 < 9) : (⟨4, h⟩ : Fin 9) = 4 := rfl

/-- In `Fin 9`, the constructor at index `5` with a bound proof equals the numeral `5`. -/
@[simp] theorem finMk9_5 (h : 5 < 9) : (⟨5, h⟩ : Fin 9) = 5 := rfl

/-- In `Fin 9`, the constructor at index `6` with a bound proof equals the numeral `6`. -/
@[simp] theorem finMk9_6 (h : 6 < 9) : (⟨6, h⟩ : Fin 9) = 6 := rfl

/-- In `Fin 9`, the constructor at index `7` with a bound proof equals the numeral `7`. -/
@[simp] theorem finMk9_7 (h : 7 < 9) : (⟨7, h⟩ : Fin 9) = 7 := rfl

/-- In `Fin 9`, the constructor at index `8` with a bound proof equals the numeral `8`. -/
@[simp] theorem finMk9_8 (h : 8 < 9) : (⟨8, h⟩ : Fin 9) = 8 := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Descent
