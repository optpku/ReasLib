/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
meta import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalTableLookups

/-!
# Exact entry lookups for the pilot ADMM certificate

The lookup lemmas evaluate the pilot candidate matrix, its triangular
factor and its diagonal pivots on the eighteen paired coordinates. Separate lemmas
normalize concrete coordinate expressions produced by expanding finite sums
and enumerating finite indices.
-/

@[expose] public section

set_option maxRecDepth 4096
set_option linter.style.longLine false

namespace ADMM.FiniteMemory.Reconstruction.Pilot

-- Each lookup is a definitional equality to an exact candidate literal.
generate_rational_lookups lookupK joined from candidateK
  with_doc "The exact rational entry of the symmetric certificate matrix `K` at row `{row}` and column `{column}`."
generate_rational_lookups lookupL joined from candidateL
  with_doc "The exact rational entry of the lower triangular factor `L` at row `{row}` and column `{column}`."
generate_rational_lookups lookupD joined from candidateD
  with_doc "The exact rational diagonal pivot at coordinate `{row}`."

-- Normalize concrete successor coordinates produced by finite-sum expansion.
/-- The successor of `0 : Fin 1` is `1 : Fin 2`. -/
@[simp] theorem lookupFinSucc1_0 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
/-- The successor of `0 : Fin 2` is `1 : Fin 3`. -/
@[simp] theorem lookupFinSucc2_0 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl
/-- The successor of `1 : Fin 2` is `2 : Fin 3`. -/
@[simp] theorem lookupFinSucc2_1 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl
/-- The successor of `0 : Fin 3` is `1 : Fin 4`. -/
@[simp] theorem lookupFinSucc3_0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl
/-- The successor of `1 : Fin 3` is `2 : Fin 4`. -/
@[simp] theorem lookupFinSucc3_1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
/-- The successor of `2 : Fin 3` is `3 : Fin 4`. -/
@[simp] theorem lookupFinSucc3_2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
/-- The successor of `0 : Fin 4` is `1 : Fin 5`. -/
@[simp] theorem lookupFinSucc4_0 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := rfl
/-- The successor of `1 : Fin 4` is `2 : Fin 5`. -/
@[simp] theorem lookupFinSucc4_1 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := rfl
/-- The successor of `2 : Fin 4` is `3 : Fin 5`. -/
@[simp] theorem lookupFinSucc4_2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl
/-- The successor of `3 : Fin 4` is `4 : Fin 5`. -/
@[simp] theorem lookupFinSucc4_3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl
/-- The successor of `0 : Fin 5` is `1 : Fin 6`. -/
@[simp] theorem lookupFinSucc5_0 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := rfl
/-- The successor of `1 : Fin 5` is `2 : Fin 6`. -/
@[simp] theorem lookupFinSucc5_1 : Fin.succ (1 : Fin 5) = (2 : Fin 6) := rfl
/-- The successor of `2 : Fin 5` is `3 : Fin 6`. -/
@[simp] theorem lookupFinSucc5_2 : Fin.succ (2 : Fin 5) = (3 : Fin 6) := rfl
/-- The successor of `3 : Fin 5` is `4 : Fin 6`. -/
@[simp] theorem lookupFinSucc5_3 : Fin.succ (3 : Fin 5) = (4 : Fin 6) := rfl
/-- The successor of `4 : Fin 5` is `5 : Fin 6`. -/
@[simp] theorem lookupFinSucc5_4 : Fin.succ (4 : Fin 5) = (5 : Fin 6) := rfl
/-- The successor of `0 : Fin 6` is `1 : Fin 7`. -/
@[simp] theorem lookupFinSucc6_0 : Fin.succ (0 : Fin 6) = (1 : Fin 7) := rfl
/-- The successor of `1 : Fin 6` is `2 : Fin 7`. -/
@[simp] theorem lookupFinSucc6_1 : Fin.succ (1 : Fin 6) = (2 : Fin 7) := rfl
/-- The successor of `2 : Fin 6` is `3 : Fin 7`. -/
@[simp] theorem lookupFinSucc6_2 : Fin.succ (2 : Fin 6) = (3 : Fin 7) := rfl
/-- The successor of `3 : Fin 6` is `4 : Fin 7`. -/
@[simp] theorem lookupFinSucc6_3 : Fin.succ (3 : Fin 6) = (4 : Fin 7) := rfl
/-- The successor of `4 : Fin 6` is `5 : Fin 7`. -/
@[simp] theorem lookupFinSucc6_4 : Fin.succ (4 : Fin 6) = (5 : Fin 7) := rfl
/-- The successor of `5 : Fin 6` is `6 : Fin 7`. -/
@[simp] theorem lookupFinSucc6_5 : Fin.succ (5 : Fin 6) = (6 : Fin 7) := rfl
/-- The successor of `0 : Fin 7` is `1 : Fin 8`. -/
@[simp] theorem lookupFinSucc7_0 : Fin.succ (0 : Fin 7) = (1 : Fin 8) := rfl
/-- The successor of `1 : Fin 7` is `2 : Fin 8`. -/
@[simp] theorem lookupFinSucc7_1 : Fin.succ (1 : Fin 7) = (2 : Fin 8) := rfl
/-- The successor of `2 : Fin 7` is `3 : Fin 8`. -/
@[simp] theorem lookupFinSucc7_2 : Fin.succ (2 : Fin 7) = (3 : Fin 8) := rfl
/-- The successor of `3 : Fin 7` is `4 : Fin 8`. -/
@[simp] theorem lookupFinSucc7_3 : Fin.succ (3 : Fin 7) = (4 : Fin 8) := rfl
/-- The successor of `4 : Fin 7` is `5 : Fin 8`. -/
@[simp] theorem lookupFinSucc7_4 : Fin.succ (4 : Fin 7) = (5 : Fin 8) := rfl
/-- The successor of `5 : Fin 7` is `6 : Fin 8`. -/
@[simp] theorem lookupFinSucc7_5 : Fin.succ (5 : Fin 7) = (6 : Fin 8) := rfl
/-- The successor of `6 : Fin 7` is `7 : Fin 8`. -/
@[simp] theorem lookupFinSucc7_6 : Fin.succ (6 : Fin 7) = (7 : Fin 8) := rfl
/-- The successor of `0 : Fin 8` is `1 : Fin 9`. -/
@[simp] theorem lookupFinSucc8_0 : Fin.succ (0 : Fin 8) = (1 : Fin 9) := rfl
/-- The successor of `1 : Fin 8` is `2 : Fin 9`. -/
@[simp] theorem lookupFinSucc8_1 : Fin.succ (1 : Fin 8) = (2 : Fin 9) := rfl
/-- The successor of `2 : Fin 8` is `3 : Fin 9`. -/
@[simp] theorem lookupFinSucc8_2 : Fin.succ (2 : Fin 8) = (3 : Fin 9) := rfl
/-- The successor of `3 : Fin 8` is `4 : Fin 9`. -/
@[simp] theorem lookupFinSucc8_3 : Fin.succ (3 : Fin 8) = (4 : Fin 9) := rfl
/-- The successor of `4 : Fin 8` is `5 : Fin 9`. -/
@[simp] theorem lookupFinSucc8_4 : Fin.succ (4 : Fin 8) = (5 : Fin 9) := rfl
/-- The successor of `5 : Fin 8` is `6 : Fin 9`. -/
@[simp] theorem lookupFinSucc8_5 : Fin.succ (5 : Fin 8) = (6 : Fin 9) := rfl
/-- The successor of `6 : Fin 8` is `7 : Fin 9`. -/
@[simp] theorem lookupFinSucc8_6 : Fin.succ (6 : Fin 8) = (7 : Fin 9) := rfl
/-- The successor of `7 : Fin 8` is `8 : Fin 9`. -/
@[simp] theorem lookupFinSucc8_7 : Fin.succ (7 : Fin 8) = (8 : Fin 9) := rfl

-- Normalize constructor coordinates emitted by fin_cases.
/-- The element of `Fin 1` constructed from `0` and its bound is the numeral `0`. -/
@[simp] theorem lookupFinMk1_0 (h : 0 < 1) : (⟨0, h⟩ : Fin 1) = 0 := rfl
/-- The element of `Fin 2` constructed from `0` and its bound is the numeral `0`. -/
@[simp] theorem lookupFinMk2_0 (h : 0 < 2) : (⟨0, h⟩ : Fin 2) = 0 := rfl
/-- The element of `Fin 2` constructed from `1` and its bound is the numeral `1`. -/
@[simp] theorem lookupFinMk2_1 (h : 1 < 2) : (⟨1, h⟩ : Fin 2) = 1 := rfl
/-- The element of `Fin 3` constructed from `0` and its bound is the numeral `0`. -/
@[simp] theorem lookupFinMk3_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
/-- The element of `Fin 3` constructed from `1` and its bound is the numeral `1`. -/
@[simp] theorem lookupFinMk3_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
/-- The element of `Fin 3` constructed from `2` and its bound is the numeral `2`. -/
@[simp] theorem lookupFinMk3_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl
/-- The element of `Fin 4` constructed from `0` and its bound is the numeral `0`. -/
@[simp] theorem lookupFinMk4_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl
/-- The element of `Fin 4` constructed from `1` and its bound is the numeral `1`. -/
@[simp] theorem lookupFinMk4_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl
/-- The element of `Fin 4` constructed from `2` and its bound is the numeral `2`. -/
@[simp] theorem lookupFinMk4_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl
/-- The element of `Fin 4` constructed from `3` and its bound is the numeral `3`. -/
@[simp] theorem lookupFinMk4_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl
/-- The element of `Fin 5` constructed from `0` and its bound is the numeral `0`. -/
@[simp] theorem lookupFinMk5_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl
/-- The element of `Fin 5` constructed from `1` and its bound is the numeral `1`. -/
@[simp] theorem lookupFinMk5_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl
/-- The element of `Fin 5` constructed from `2` and its bound is the numeral `2`. -/
@[simp] theorem lookupFinMk5_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl
/-- The element of `Fin 5` constructed from `3` and its bound is the numeral `3`. -/
@[simp] theorem lookupFinMk5_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl
/-- The element of `Fin 5` constructed from `4` and its bound is the numeral `4`. -/
@[simp] theorem lookupFinMk5_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl
/-- The element of `Fin 6` constructed from `0` and its bound is the numeral `0`. -/
@[simp] theorem lookupFinMk6_0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl
/-- The element of `Fin 6` constructed from `1` and its bound is the numeral `1`. -/
@[simp] theorem lookupFinMk6_1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl
/-- The element of `Fin 6` constructed from `2` and its bound is the numeral `2`. -/
@[simp] theorem lookupFinMk6_2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl
/-- The element of `Fin 6` constructed from `3` and its bound is the numeral `3`. -/
@[simp] theorem lookupFinMk6_3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl
/-- The element of `Fin 6` constructed from `4` and its bound is the numeral `4`. -/
@[simp] theorem lookupFinMk6_4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl
/-- The element of `Fin 6` constructed from `5` and its bound is the numeral `5`. -/
@[simp] theorem lookupFinMk6_5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl
/-- The element of `Fin 7` constructed from `0` and its bound is the numeral `0`. -/
@[simp] theorem lookupFinMk7_0 (h : 0 < 7) : (⟨0, h⟩ : Fin 7) = 0 := rfl
/-- The element of `Fin 7` constructed from `1` and its bound is the numeral `1`. -/
@[simp] theorem lookupFinMk7_1 (h : 1 < 7) : (⟨1, h⟩ : Fin 7) = 1 := rfl
/-- The element of `Fin 7` constructed from `2` and its bound is the numeral `2`. -/
@[simp] theorem lookupFinMk7_2 (h : 2 < 7) : (⟨2, h⟩ : Fin 7) = 2 := rfl
/-- The element of `Fin 7` constructed from `3` and its bound is the numeral `3`. -/
@[simp] theorem lookupFinMk7_3 (h : 3 < 7) : (⟨3, h⟩ : Fin 7) = 3 := rfl
/-- The element of `Fin 7` constructed from `4` and its bound is the numeral `4`. -/
@[simp] theorem lookupFinMk7_4 (h : 4 < 7) : (⟨4, h⟩ : Fin 7) = 4 := rfl
/-- The element of `Fin 7` constructed from `5` and its bound is the numeral `5`. -/
@[simp] theorem lookupFinMk7_5 (h : 5 < 7) : (⟨5, h⟩ : Fin 7) = 5 := rfl
/-- The element of `Fin 7` constructed from `6` and its bound is the numeral `6`. -/
@[simp] theorem lookupFinMk7_6 (h : 6 < 7) : (⟨6, h⟩ : Fin 7) = 6 := rfl
/-- The element of `Fin 8` constructed from `0` and its bound is the numeral `0`. -/
@[simp] theorem lookupFinMk8_0 (h : 0 < 8) : (⟨0, h⟩ : Fin 8) = 0 := rfl
/-- The element of `Fin 8` constructed from `1` and its bound is the numeral `1`. -/
@[simp] theorem lookupFinMk8_1 (h : 1 < 8) : (⟨1, h⟩ : Fin 8) = 1 := rfl
/-- The element of `Fin 8` constructed from `2` and its bound is the numeral `2`. -/
@[simp] theorem lookupFinMk8_2 (h : 2 < 8) : (⟨2, h⟩ : Fin 8) = 2 := rfl
/-- The element of `Fin 8` constructed from `3` and its bound is the numeral `3`. -/
@[simp] theorem lookupFinMk8_3 (h : 3 < 8) : (⟨3, h⟩ : Fin 8) = 3 := rfl
/-- The element of `Fin 8` constructed from `4` and its bound is the numeral `4`. -/
@[simp] theorem lookupFinMk8_4 (h : 4 < 8) : (⟨4, h⟩ : Fin 8) = 4 := rfl
/-- The element of `Fin 8` constructed from `5` and its bound is the numeral `5`. -/
@[simp] theorem lookupFinMk8_5 (h : 5 < 8) : (⟨5, h⟩ : Fin 8) = 5 := rfl
/-- The element of `Fin 8` constructed from `6` and its bound is the numeral `6`. -/
@[simp] theorem lookupFinMk8_6 (h : 6 < 8) : (⟨6, h⟩ : Fin 8) = 6 := rfl
/-- The element of `Fin 8` constructed from `7` and its bound is the numeral `7`. -/
@[simp] theorem lookupFinMk8_7 (h : 7 < 8) : (⟨7, h⟩ : Fin 8) = 7 := rfl
/-- The element of `Fin 9` constructed from `0` and its bound is the numeral `0`. -/
@[simp] theorem lookupFinMk9_0 (h : 0 < 9) : (⟨0, h⟩ : Fin 9) = 0 := rfl
/-- The element of `Fin 9` constructed from `1` and its bound is the numeral `1`. -/
@[simp] theorem lookupFinMk9_1 (h : 1 < 9) : (⟨1, h⟩ : Fin 9) = 1 := rfl
/-- The element of `Fin 9` constructed from `2` and its bound is the numeral `2`. -/
@[simp] theorem lookupFinMk9_2 (h : 2 < 9) : (⟨2, h⟩ : Fin 9) = 2 := rfl
/-- The element of `Fin 9` constructed from `3` and its bound is the numeral `3`. -/
@[simp] theorem lookupFinMk9_3 (h : 3 < 9) : (⟨3, h⟩ : Fin 9) = 3 := rfl
/-- The element of `Fin 9` constructed from `4` and its bound is the numeral `4`. -/
@[simp] theorem lookupFinMk9_4 (h : 4 < 9) : (⟨4, h⟩ : Fin 9) = 4 := rfl
/-- The element of `Fin 9` constructed from `5` and its bound is the numeral `5`. -/
@[simp] theorem lookupFinMk9_5 (h : 5 < 9) : (⟨5, h⟩ : Fin 9) = 5 := rfl
/-- The element of `Fin 9` constructed from `6` and its bound is the numeral `6`. -/
@[simp] theorem lookupFinMk9_6 (h : 6 < 9) : (⟨6, h⟩ : Fin 9) = 6 := rfl
/-- The element of `Fin 9` constructed from `7` and its bound is the numeral `7`. -/
@[simp] theorem lookupFinMk9_7 (h : 7 < 9) : (⟨7, h⟩ : Fin 9) = 7 := rfl
/-- The element of `Fin 9` constructed from `8` and its bound is the numeral `8`. -/
@[simp] theorem lookupFinMk9_8 (h : 8 < 9) : (⟨8, h⟩ : Fin 9) = 8 := rfl

end ADMM.FiniteMemory.Reconstruction.Pilot
