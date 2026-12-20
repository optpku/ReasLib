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

/-! Exact rational entries and finite coordinate normalizations for finite-memory ADMM
certificates with memory length eight, including lower-endpoint matrix entries and pivots
at `187/100` and exact lower-endpoint descent certificate entries. The module also gives
exact matrix entries and diagonal pivots for the lower-endpoint matrix and descent
certificates and the upper-endpoint lower certificate with memory length two. It also gives
the exact entries and pivots of the memory-eight lower certificate at the upper endpoint
`47/25`. -/

@[expose] public section

set_option linter.style.longLine false

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational certificate matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the unit lower factor at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational pivot at coordinate `{row}`."

/-- The constructor with value `0` and a proof of `0 < 1` equals the numeral `0` in `Fin 1`. -/
@[simp] theorem finMk1_0 (h : 0 < 1) : (⟨0, h⟩ : Fin 1) = 0 := rfl

/-- The successor of `0` in `Fin 1` equals the numeral `1` in `Fin 2`. -/
@[simp] theorem finSucc1_0 : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl

/-- The constructor with value `0` and a proof of `0 < 2` equals the numeral `0` in `Fin 2`. -/
@[simp] theorem finMk2_0 (h : 0 < 2) : (⟨0, h⟩ : Fin 2) = 0 := rfl

/-- The successor of `0` in `Fin 2` equals the numeral `1` in `Fin 3`. -/
@[simp] theorem finSucc2_0 : Fin.succ (0 : Fin 2) = (1 : Fin 3) := rfl

/-- The constructor with value `1` and a proof of `1 < 2` equals the numeral `1` in `Fin 2`. -/
@[simp] theorem finMk2_1 (h : 1 < 2) : (⟨1, h⟩ : Fin 2) = 1 := rfl

/-- The successor of `1` in `Fin 2` equals the numeral `2` in `Fin 3`. -/
@[simp] theorem finSucc2_1 : Fin.succ (1 : Fin 2) = (2 : Fin 3) := rfl

/-- The constructor with value `0` and a proof of `0 < 3` equals the numeral `0` in `Fin 3`. -/
@[simp] theorem finMk3_0 (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl

/-- The successor of `0` in `Fin 3` equals the numeral `1` in `Fin 4`. -/
@[simp] theorem finSucc3_0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := rfl

/-- The constructor with value `1` and a proof of `1 < 3` equals the numeral `1` in `Fin 3`. -/
@[simp] theorem finMk3_1 (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl

/-- The successor of `1` in `Fin 3` equals the numeral `2` in `Fin 4`. -/
@[simp] theorem finSucc3_1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl

/-- The constructor with value `2` and a proof of `2 < 3` equals the numeral `2` in `Fin 3`. -/
@[simp] theorem finMk3_2 (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

/-- The successor of `2` in `Fin 3` equals the numeral `3` in `Fin 4`. -/
@[simp] theorem finSucc3_2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl

/-- The constructor with value `0` and a proof of `0 < 4` equals the numeral `0` in `Fin 4`. -/
@[simp] theorem finMk4_0 (h : 0 < 4) : (⟨0, h⟩ : Fin 4) = 0 := rfl

/-- The successor of `0` in `Fin 4` equals the numeral `1` in `Fin 5`. -/
@[simp] theorem finSucc4_0 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := rfl

/-- The constructor with value `1` and a proof of `1 < 4` equals the numeral `1` in `Fin 4`. -/
@[simp] theorem finMk4_1 (h : 1 < 4) : (⟨1, h⟩ : Fin 4) = 1 := rfl

/-- The successor of `1` in `Fin 4` equals the numeral `2` in `Fin 5`. -/
@[simp] theorem finSucc4_1 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := rfl

/-- The constructor with value `2` and a proof of `2 < 4` equals the numeral `2` in `Fin 4`. -/
@[simp] theorem finMk4_2 (h : 2 < 4) : (⟨2, h⟩ : Fin 4) = 2 := rfl

/-- The successor of `2` in `Fin 4` equals the numeral `3` in `Fin 5`. -/
@[simp] theorem finSucc4_2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl

/-- The constructor with value `3` and a proof of `3 < 4` equals the numeral `3` in `Fin 4`. -/
@[simp] theorem finMk4_3 (h : 3 < 4) : (⟨3, h⟩ : Fin 4) = 3 := rfl

/-- The successor of `3` in `Fin 4` equals the numeral `4` in `Fin 5`. -/
@[simp] theorem finSucc4_3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl

/-- The constructor with value `0` and a proof of `0 < 5` equals the numeral `0` in `Fin 5`. -/
@[simp] theorem finMk5_0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = 0 := rfl

/-- The successor of `0` in `Fin 5` equals the numeral `1` in `Fin 6`. -/
@[simp] theorem finSucc5_0 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := rfl

/-- The constructor with value `1` and a proof of `1 < 5` equals the numeral `1` in `Fin 5`. -/
@[simp] theorem finMk5_1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = 1 := rfl

/-- The successor of `1` in `Fin 5` equals the numeral `2` in `Fin 6`. -/
@[simp] theorem finSucc5_1 : Fin.succ (1 : Fin 5) = (2 : Fin 6) := rfl

/-- The constructor with value `2` and a proof of `2 < 5` equals the numeral `2` in `Fin 5`. -/
@[simp] theorem finMk5_2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = 2 := rfl

/-- The successor of `2` in `Fin 5` equals the numeral `3` in `Fin 6`. -/
@[simp] theorem finSucc5_2 : Fin.succ (2 : Fin 5) = (3 : Fin 6) := rfl

/-- The constructor with value `3` and a proof of `3 < 5` equals the numeral `3` in `Fin 5`. -/
@[simp] theorem finMk5_3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = 3 := rfl

/-- The successor of `3` in `Fin 5` equals the numeral `4` in `Fin 6`. -/
@[simp] theorem finSucc5_3 : Fin.succ (3 : Fin 5) = (4 : Fin 6) := rfl

/-- The constructor with value `4` and a proof of `4 < 5` equals the numeral `4` in `Fin 5`. -/
@[simp] theorem finMk5_4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = 4 := rfl

/-- The successor of `4` in `Fin 5` equals the numeral `5` in `Fin 6`. -/
@[simp] theorem finSucc5_4 : Fin.succ (4 : Fin 5) = (5 : Fin 6) := rfl

/-- The constructor with value `0` and a proof of `0 < 6` equals the numeral `0` in `Fin 6`. -/
@[simp] theorem finMk6_0 (h : 0 < 6) : (⟨0, h⟩ : Fin 6) = 0 := rfl

/-- The successor of `0` in `Fin 6` equals the numeral `1` in `Fin 7`. -/
@[simp] theorem finSucc6_0 : Fin.succ (0 : Fin 6) = (1 : Fin 7) := rfl

/-- The constructor with value `1` and a proof of `1 < 6` equals the numeral `1` in `Fin 6`. -/
@[simp] theorem finMk6_1 (h : 1 < 6) : (⟨1, h⟩ : Fin 6) = 1 := rfl

/-- The successor of `1` in `Fin 6` equals the numeral `2` in `Fin 7`. -/
@[simp] theorem finSucc6_1 : Fin.succ (1 : Fin 6) = (2 : Fin 7) := rfl

/-- The constructor with value `2` and a proof of `2 < 6` equals the numeral `2` in `Fin 6`. -/
@[simp] theorem finMk6_2 (h : 2 < 6) : (⟨2, h⟩ : Fin 6) = 2 := rfl

/-- The successor of `2` in `Fin 6` equals the numeral `3` in `Fin 7`. -/
@[simp] theorem finSucc6_2 : Fin.succ (2 : Fin 6) = (3 : Fin 7) := rfl

/-- The constructor with value `3` and a proof of `3 < 6` equals the numeral `3` in `Fin 6`. -/
@[simp] theorem finMk6_3 (h : 3 < 6) : (⟨3, h⟩ : Fin 6) = 3 := rfl

/-- The successor of `3` in `Fin 6` equals the numeral `4` in `Fin 7`. -/
@[simp] theorem finSucc6_3 : Fin.succ (3 : Fin 6) = (4 : Fin 7) := rfl

/-- The constructor with value `4` and a proof of `4 < 6` equals the numeral `4` in `Fin 6`. -/
@[simp] theorem finMk6_4 (h : 4 < 6) : (⟨4, h⟩ : Fin 6) = 4 := rfl

/-- The successor of `4` in `Fin 6` equals the numeral `5` in `Fin 7`. -/
@[simp] theorem finSucc6_4 : Fin.succ (4 : Fin 6) = (5 : Fin 7) := rfl

/-- The constructor with value `5` and a proof of `5 < 6` equals the numeral `5` in `Fin 6`. -/
@[simp] theorem finMk6_5 (h : 5 < 6) : (⟨5, h⟩ : Fin 6) = 5 := rfl

/-- The successor of `5` in `Fin 6` equals the numeral `6` in `Fin 7`. -/
@[simp] theorem finSucc6_5 : Fin.succ (5 : Fin 6) = (6 : Fin 7) := rfl

/-- The constructor with value `0` and a proof of `0 < 7` equals the numeral `0` in `Fin 7`. -/
@[simp] theorem finMk7_0 (h : 0 < 7) : (⟨0, h⟩ : Fin 7) = 0 := rfl

/-- The successor of `0` in `Fin 7` equals the numeral `1` in `Fin 8`. -/
@[simp] theorem finSucc7_0 : Fin.succ (0 : Fin 7) = (1 : Fin 8) := rfl

/-- The constructor with value `1` and a proof of `1 < 7` equals the numeral `1` in `Fin 7`. -/
@[simp] theorem finMk7_1 (h : 1 < 7) : (⟨1, h⟩ : Fin 7) = 1 := rfl

/-- The successor of `1` in `Fin 7` equals the numeral `2` in `Fin 8`. -/
@[simp] theorem finSucc7_1 : Fin.succ (1 : Fin 7) = (2 : Fin 8) := rfl

/-- The constructor with value `2` and a proof of `2 < 7` equals the numeral `2` in `Fin 7`. -/
@[simp] theorem finMk7_2 (h : 2 < 7) : (⟨2, h⟩ : Fin 7) = 2 := rfl

/-- The successor of `2` in `Fin 7` equals the numeral `3` in `Fin 8`. -/
@[simp] theorem finSucc7_2 : Fin.succ (2 : Fin 7) = (3 : Fin 8) := rfl

/-- The constructor with value `3` and a proof of `3 < 7` equals the numeral `3` in `Fin 7`. -/
@[simp] theorem finMk7_3 (h : 3 < 7) : (⟨3, h⟩ : Fin 7) = 3 := rfl

/-- The successor of `3` in `Fin 7` equals the numeral `4` in `Fin 8`. -/
@[simp] theorem finSucc7_3 : Fin.succ (3 : Fin 7) = (4 : Fin 8) := rfl

/-- The constructor with value `4` and a proof of `4 < 7` equals the numeral `4` in `Fin 7`. -/
@[simp] theorem finMk7_4 (h : 4 < 7) : (⟨4, h⟩ : Fin 7) = 4 := rfl

/-- The successor of `4` in `Fin 7` equals the numeral `5` in `Fin 8`. -/
@[simp] theorem finSucc7_4 : Fin.succ (4 : Fin 7) = (5 : Fin 8) := rfl

/-- The constructor with value `5` and a proof of `5 < 7` equals the numeral `5` in `Fin 7`. -/
@[simp] theorem finMk7_5 (h : 5 < 7) : (⟨5, h⟩ : Fin 7) = 5 := rfl

/-- The successor of `5` in `Fin 7` equals the numeral `6` in `Fin 8`. -/
@[simp] theorem finSucc7_5 : Fin.succ (5 : Fin 7) = (6 : Fin 8) := rfl

/-- The constructor with value `6` and a proof of `6 < 7` equals the numeral `6` in `Fin 7`. -/
@[simp] theorem finMk7_6 (h : 6 < 7) : (⟨6, h⟩ : Fin 7) = 6 := rfl

/-- The successor of `6` in `Fin 7` equals the numeral `7` in `Fin 8`. -/
@[simp] theorem finSucc7_6 : Fin.succ (6 : Fin 7) = (7 : Fin 8) := rfl

/-- The constructor with value `0` and a proof of `0 < 8` equals the numeral `0` in `Fin 8`. -/
@[simp] theorem finMk8_0 (h : 0 < 8) : (⟨0, h⟩ : Fin 8) = 0 := rfl

/-- The successor of `0` in `Fin 8` equals the numeral `1` in `Fin 9`. -/
@[simp] theorem finSucc8_0 : Fin.succ (0 : Fin 8) = (1 : Fin 9) := rfl

/-- The constructor with value `1` and a proof of `1 < 8` equals the numeral `1` in `Fin 8`. -/
@[simp] theorem finMk8_1 (h : 1 < 8) : (⟨1, h⟩ : Fin 8) = 1 := rfl

/-- The successor of `1` in `Fin 8` equals the numeral `2` in `Fin 9`. -/
@[simp] theorem finSucc8_1 : Fin.succ (1 : Fin 8) = (2 : Fin 9) := rfl

/-- The constructor with value `2` and a proof of `2 < 8` equals the numeral `2` in `Fin 8`. -/
@[simp] theorem finMk8_2 (h : 2 < 8) : (⟨2, h⟩ : Fin 8) = 2 := rfl

/-- The successor of `2` in `Fin 8` equals the numeral `3` in `Fin 9`. -/
@[simp] theorem finSucc8_2 : Fin.succ (2 : Fin 8) = (3 : Fin 9) := rfl

/-- The constructor with value `3` and a proof of `3 < 8` equals the numeral `3` in `Fin 8`. -/
@[simp] theorem finMk8_3 (h : 3 < 8) : (⟨3, h⟩ : Fin 8) = 3 := rfl

/-- The successor of `3` in `Fin 8` equals the numeral `4` in `Fin 9`. -/
@[simp] theorem finSucc8_3 : Fin.succ (3 : Fin 8) = (4 : Fin 9) := rfl

/-- The constructor with value `4` and a proof of `4 < 8` equals the numeral `4` in `Fin 8`. -/
@[simp] theorem finMk8_4 (h : 4 < 8) : (⟨4, h⟩ : Fin 8) = 4 := rfl

/-- The successor of `4` in `Fin 8` equals the numeral `5` in `Fin 9`. -/
@[simp] theorem finSucc8_4 : Fin.succ (4 : Fin 8) = (5 : Fin 9) := rfl

/-- The constructor with value `5` and a proof of `5 < 8` equals the numeral `5` in `Fin 8`. -/
@[simp] theorem finMk8_5 (h : 5 < 8) : (⟨5, h⟩ : Fin 8) = 5 := rfl

/-- The successor of `5` in `Fin 8` equals the numeral `6` in `Fin 9`. -/
@[simp] theorem finSucc8_5 : Fin.succ (5 : Fin 8) = (6 : Fin 9) := rfl

/-- The constructor with value `6` and a proof of `6 < 8` equals the numeral `6` in `Fin 8`. -/
@[simp] theorem finMk8_6 (h : 6 < 8) : (⟨6, h⟩ : Fin 8) = 6 := rfl

/-- The successor of `6` in `Fin 8` equals the numeral `7` in `Fin 9`. -/
@[simp] theorem finSucc8_6 : Fin.succ (6 : Fin 8) = (7 : Fin 9) := rfl

/-- The constructor with value `7` and a proof of `7 < 8` equals the numeral `7` in `Fin 8`. -/
@[simp] theorem finMk8_7 (h : 7 < 8) : (⟨7, h⟩ : Fin 8) = 7 := rfl

/-- The successor of `7` in `Fin 8` equals the numeral `8` in `Fin 9`. -/
@[simp] theorem finSucc8_7 : Fin.succ (7 : Fin 8) = (8 : Fin 9) := rfl

/-- The constructor with value `0` and a proof of `0 < 9` equals the numeral `0` in `Fin 9`. -/
@[simp] theorem finMk9_0 (h : 0 < 9) : (⟨0, h⟩ : Fin 9) = 0 := rfl

/-- The constructor with value `1` and a proof of `1 < 9` equals the numeral `1` in `Fin 9`. -/
@[simp] theorem finMk9_1 (h : 1 < 9) : (⟨1, h⟩ : Fin 9) = 1 := rfl

/-- The constructor with value `2` and a proof of `2 < 9` equals the numeral `2` in `Fin 9`. -/
@[simp] theorem finMk9_2 (h : 2 < 9) : (⟨2, h⟩ : Fin 9) = 2 := rfl

/-- The constructor with value `3` and a proof of `3 < 9` equals the numeral `3` in `Fin 9`. -/
@[simp] theorem finMk9_3 (h : 3 < 9) : (⟨3, h⟩ : Fin 9) = 3 := rfl

/-- The constructor with value `4` and a proof of `4 < 9` equals the numeral `4` in `Fin 9`. -/
@[simp] theorem finMk9_4 (h : 4 < 9) : (⟨4, h⟩ : Fin 9) = 4 := rfl

/-- The constructor with value `5` and a proof of `5 < 9` equals the numeral `5` in `Fin 9`. -/
@[simp] theorem finMk9_5 (h : 5 < 9) : (⟨5, h⟩ : Fin 9) = 5 := rfl

/-- The constructor with value `6` and a proof of `6 < 9` equals the numeral `6` in `Fin 9`. -/
@[simp] theorem finMk9_6 (h : 6 < 9) : (⟨6, h⟩ : Fin 9) = 6 := rfl

/-- The constructor with value `7` and a proof of `7 < 9` equals the numeral `7` in `Fin 9`. -/
@[simp] theorem finMk9_7 (h : 7 < 9) : (⟨7, h⟩ : Fin 9) = 7 := rfl

/-- The constructor with value `8` and a proof of `8 < 9` equals the numeral `8` in `Fin 9`. -/
@[simp] theorem finMk9_8 (h : 8 < 9) : (⟨8, h⟩ : Fin 9) = 8 := rfl

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational descent matrix `K` at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the candidate unit lower-triangular factor `L` at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact diagonal pivot `D` of the rational descent certificate at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the memory-two lower-endpoint candidate matrix `K` at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the memory-two lower-endpoint candidate unit lower-triangular factor `L` at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact candidate diagonal pivot `D` of the memory-two lower-endpoint certificate at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational lower certificate matrix at row `{row}` and column `{column}` for memory-two ADMM at `17/10`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the rational candidate unit lower-triangular LDL factor at row `{row}` and column `{column}` for memory-two ADMM at `17/10`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational candidate LDL pivot at coordinate `{row}` for the lower certificate of memory-two ADMM at `17/10`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact rational candidate matrix entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact rational candidate unit lower triangular factor entry at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational candidate diagonal pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact rational entry of the certificate matrix `candidateK` at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact rational entry of the unit lower factor `candidateL` at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational diagonal pivot of `candidateD` at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Descent

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational descent matrix at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the rational LDL lower-factor candidate at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational LDL pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Descent

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational certificate matrix at row `{row}` and column `{column}` for the lower certificate of memory-eight ADMM at `187/100`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the candidate rational LDL lower factor at row `{row}` and column `{column}` for the lower certificate of memory-eight ADMM at `187/100`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational candidate LDL pivot at coordinate `{row}` for the lower certificate of memory-eight ADMM at `187/100`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the certificate matrix at `47/25`, at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the candidate lower factor at `47/25`, at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact diagonal pivot at coordinate `{row}` for the rational certificate at `47/25`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.Lower

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Lower

generate_rational_lookups lookupK joined from candidateK
  with_doc "Exact entry of the rational lower-certificate matrix at the memory-six upper endpoint at row `{row}` and column `{column}`."

generate_rational_lookups lookupL joined from candidateL
  with_doc "Exact entry of the rational candidate unit lower triangular LDL factor at row `{row}` and column `{column}`."

generate_rational_lookups lookupD joined from candidateD
  with_doc "Exact rational candidate LDL diagonal pivot at coordinate `{row}`."

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.Lower
