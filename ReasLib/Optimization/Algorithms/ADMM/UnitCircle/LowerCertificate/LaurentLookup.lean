/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Data.Tree.ChunkLookup
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentNumerators

/-!
# Lookup tables for Laurent numerators

Chunked trees store the integer numerators of the shared diagonal quotient, the
second and cross quotients at both endpoints, and the two shifted determinants.
The validation lemmas relate tree lookups to the original numerator lists. The
quotient lists have 513 entries and the determinant lists have 1025.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Determinant

/-- Chunk tree for the integer Laurent numerators of the diagonal quotient shared by both endpoints,
in ascending coefficient order. -/
def diagonalTree : LookupTree (List ℤ) :=
  (.node 8
    (.node 4
      (.node 2
        (.node 1
          (.leaf diagonalNumeratorsChunk0)
          (.leaf diagonalNumeratorsChunk1))
        (.node 1
          (.leaf diagonalNumeratorsChunk2)
          (.leaf diagonalNumeratorsChunk3)))
      (.node 2
        (.node 1
          (.leaf diagonalNumeratorsChunk4)
          (.leaf diagonalNumeratorsChunk5))
        (.node 1
          (.leaf diagonalNumeratorsChunk6)
          (.leaf diagonalNumeratorsChunk7))))
    (.node 4
      (.node 2
        (.node 1
          (.leaf diagonalNumeratorsChunk8)
          (.leaf diagonalNumeratorsChunk9))
        (.node 1
          (.leaf diagonalNumeratorsChunk10)
          (.leaf diagonalNumeratorsChunk11)))
      (.node 2
        (.node 1
          (.leaf diagonalNumeratorsChunk12)
          (.leaf diagonalNumeratorsChunk13))
        (.node 1
          (.leaf diagonalNumeratorsChunk14)
          (.node 1
            (.leaf diagonalNumeratorsChunk15)
            (.leaf diagonalNumeratorsChunk16))))))

/-- The tree for the diagonal quotient shared by both endpoints has leaves of length at most 32
and each left subtree has length 32 times its node’s split. -/
theorem diagonalTree_valid : LookupTree.validChunks diagonalTree := by decide +kernel

/-- Concatenating the leaves from left to right recovers the Laurent numerator list for
the diagonal quotient shared by both endpoints. -/
theorem diagonalTree_flat : LookupTree.flattenChunks diagonalTree = diagonalNumerators := by
  simp only [diagonalTree, LookupTree.flattenChunks, diagonalNumerators, List.append_assoc]

/-- The Laurent numerator of the diagonal quotient shared by both endpoints at index `i`,
read from its chunk tree for `i < 513` and zero for larger indices. -/
def diagonalCoefficient (i : ℕ) : ℤ :=
  if i < 513 then LookupTree.chunkLookup diagonalTree i 0 else 0

/-- At every natural index, the chunk evaluator for the diagonal quotient shared by both endpoints
agrees with numerator list lookup with default zero. -/
theorem diagonalCoefficient_eq (i : ℕ) :
    diagonalCoefficient i = diagonalNumerators.getD i 0 := by
  by_cases hi : i < 513
  · rw [diagonalCoefficient, ite_eq_left hi]
    have h := LookupTree.chunkLookup_eq_getD diagonalTree diagonalTree_valid i
      (by rw [diagonalTree_flat, diagonal_length]; exact hi) (0 : ℤ)
    simpa only [diagonalTree_flat] using h
  · rw [diagonalCoefficient, ite_eq_right hi, List.getD_eq_default _ _
      (by rw [diagonal_length]; omega)]

/-- Chunk tree for the integer Laurent numerators of the start endpoint’s second-diagonal quotient,
in ascending coefficient order. -/
def startSecondTree : LookupTree (List ℤ) :=
  (.node 8
    (.node 4
      (.node 2
        (.node 1
          (.leaf startSecondNumeratorsChunk0)
          (.leaf startSecondNumeratorsChunk1))
        (.node 1
          (.leaf startSecondNumeratorsChunk2)
          (.leaf startSecondNumeratorsChunk3)))
      (.node 2
        (.node 1
          (.leaf startSecondNumeratorsChunk4)
          (.leaf startSecondNumeratorsChunk5))
        (.node 1
          (.leaf startSecondNumeratorsChunk6)
          (.leaf startSecondNumeratorsChunk7))))
    (.node 4
      (.node 2
        (.node 1
          (.leaf startSecondNumeratorsChunk8)
          (.leaf startSecondNumeratorsChunk9))
        (.node 1
          (.leaf startSecondNumeratorsChunk10)
          (.leaf startSecondNumeratorsChunk11)))
      (.node 2
        (.node 1
          (.leaf startSecondNumeratorsChunk12)
          (.leaf startSecondNumeratorsChunk13))
        (.node 1
          (.leaf startSecondNumeratorsChunk14)
          (.node 1
            (.leaf startSecondNumeratorsChunk15)
            (.leaf startSecondNumeratorsChunk16))))))

/-- The tree for the start endpoint’s second-diagonal quotient has leaves of length at most 32
and each left subtree has length 32 times its node’s split. -/
theorem startSecondTree_valid : LookupTree.validChunks startSecondTree := by decide +kernel

/-- Concatenating the leaves from left to right recovers the Laurent numerator list for
the start endpoint’s second-diagonal quotient. -/
theorem startSecondTree_flat : LookupTree.flattenChunks startSecondTree = startSecondNumerators := by
  simp only [startSecondTree, LookupTree.flattenChunks, startSecondNumerators, List.append_assoc]

/-- The Laurent numerator of the start endpoint’s second-diagonal quotient at index `i`,
read from its chunk tree for `i < 513` and zero for larger indices. -/
def startSecondCoefficient (i : ℕ) : ℤ :=
  if i < 513 then LookupTree.chunkLookup startSecondTree i 0 else 0

/-- At every natural index, the chunk evaluator for the start endpoint’s second-diagonal quotient
agrees with numerator list lookup with default zero. -/
theorem startSecondCoefficient_eq (i : ℕ) :
    startSecondCoefficient i = startSecondNumerators.getD i 0 := by
  by_cases hi : i < 513
  · rw [startSecondCoefficient, ite_eq_left hi]
    have h := LookupTree.chunkLookup_eq_getD startSecondTree startSecondTree_valid i
      (by rw [startSecondTree_flat, startSecond_length]; exact hi) (0 : ℤ)
    simpa only [startSecondTree_flat] using h
  · rw [startSecondCoefficient, ite_eq_right hi, List.getD_eq_default _ _
      (by rw [startSecond_length]; omega)]

/-- Chunk tree for the integer Laurent numerators of the start endpoint’s cross quotient,
in ascending coefficient order. -/
def startCrossTree : LookupTree (List ℤ) :=
  (.node 8
    (.node 4
      (.node 2
        (.node 1
          (.leaf startCrossNumeratorsChunk0)
          (.leaf startCrossNumeratorsChunk1))
        (.node 1
          (.leaf startCrossNumeratorsChunk2)
          (.leaf startCrossNumeratorsChunk3)))
      (.node 2
        (.node 1
          (.leaf startCrossNumeratorsChunk4)
          (.leaf startCrossNumeratorsChunk5))
        (.node 1
          (.leaf startCrossNumeratorsChunk6)
          (.leaf startCrossNumeratorsChunk7))))
    (.node 4
      (.node 2
        (.node 1
          (.leaf startCrossNumeratorsChunk8)
          (.leaf startCrossNumeratorsChunk9))
        (.node 1
          (.leaf startCrossNumeratorsChunk10)
          (.leaf startCrossNumeratorsChunk11)))
      (.node 2
        (.node 1
          (.leaf startCrossNumeratorsChunk12)
          (.leaf startCrossNumeratorsChunk13))
        (.node 1
          (.leaf startCrossNumeratorsChunk14)
          (.node 1
            (.leaf startCrossNumeratorsChunk15)
            (.leaf startCrossNumeratorsChunk16))))))

/-- The tree for the start endpoint’s cross quotient has leaves of length at most 32
and each left subtree has length 32 times its node’s split. -/
theorem startCrossTree_valid : LookupTree.validChunks startCrossTree := by decide +kernel

/-- Concatenating the leaves from left to right recovers the Laurent numerator list for
the start endpoint’s cross quotient. -/
theorem startCrossTree_flat : LookupTree.flattenChunks startCrossTree = startCrossNumerators := by
  simp only [startCrossTree, LookupTree.flattenChunks, startCrossNumerators, List.append_assoc]

/-- The Laurent numerator of the start endpoint’s cross quotient at index `i`,
read from its chunk tree for `i < 513` and zero for larger indices. -/
def startCrossCoefficient (i : ℕ) : ℤ :=
  if i < 513 then LookupTree.chunkLookup startCrossTree i 0 else 0

/-- At every natural index, the chunk evaluator for the start endpoint’s cross quotient
agrees with numerator list lookup with default zero. -/
theorem startCrossCoefficient_eq (i : ℕ) :
    startCrossCoefficient i = startCrossNumerators.getD i 0 := by
  by_cases hi : i < 513
  · rw [startCrossCoefficient, ite_eq_left hi]
    have h := LookupTree.chunkLookup_eq_getD startCrossTree startCrossTree_valid i
      (by rw [startCrossTree_flat, startCross_length]; exact hi) (0 : ℤ)
    simpa only [startCrossTree_flat] using h
  · rw [startCrossCoefficient, ite_eq_right hi, List.getD_eq_default _ _
      (by rw [startCross_length]; omega)]

/-- Chunk tree for the integer Laurent numerators of the lower endpoint’s second-diagonal quotient,
in ascending coefficient order. -/
def lowerSecondTree : LookupTree (List ℤ) :=
  (.node 8
    (.node 4
      (.node 2
        (.node 1
          (.leaf lowerSecondNumeratorsChunk0)
          (.leaf lowerSecondNumeratorsChunk1))
        (.node 1
          (.leaf lowerSecondNumeratorsChunk2)
          (.leaf lowerSecondNumeratorsChunk3)))
      (.node 2
        (.node 1
          (.leaf lowerSecondNumeratorsChunk4)
          (.leaf lowerSecondNumeratorsChunk5))
        (.node 1
          (.leaf lowerSecondNumeratorsChunk6)
          (.leaf lowerSecondNumeratorsChunk7))))
    (.node 4
      (.node 2
        (.node 1
          (.leaf lowerSecondNumeratorsChunk8)
          (.leaf lowerSecondNumeratorsChunk9))
        (.node 1
          (.leaf lowerSecondNumeratorsChunk10)
          (.leaf lowerSecondNumeratorsChunk11)))
      (.node 2
        (.node 1
          (.leaf lowerSecondNumeratorsChunk12)
          (.leaf lowerSecondNumeratorsChunk13))
        (.node 1
          (.leaf lowerSecondNumeratorsChunk14)
          (.node 1
            (.leaf lowerSecondNumeratorsChunk15)
            (.leaf lowerSecondNumeratorsChunk16))))))

/-- The tree for the lower endpoint’s second-diagonal quotient has leaves of length at most 32
and each left subtree has length 32 times its node’s split. -/
theorem lowerSecondTree_valid : LookupTree.validChunks lowerSecondTree := by decide +kernel

/-- Concatenating the leaves from left to right recovers the Laurent numerator list for
the lower endpoint’s second-diagonal quotient. -/
theorem lowerSecondTree_flat : LookupTree.flattenChunks lowerSecondTree = lowerSecondNumerators := by
  simp only [lowerSecondTree, LookupTree.flattenChunks, lowerSecondNumerators, List.append_assoc]

/-- The Laurent numerator of the lower endpoint’s second-diagonal quotient at index `i`,
read from its chunk tree for `i < 513` and zero for larger indices. -/
def lowerSecondCoefficient (i : ℕ) : ℤ :=
  if i < 513 then LookupTree.chunkLookup lowerSecondTree i 0 else 0

/-- At every natural index, the chunk evaluator for the lower endpoint’s second-diagonal quotient
agrees with numerator list lookup with default zero. -/
theorem lowerSecondCoefficient_eq (i : ℕ) :
    lowerSecondCoefficient i = lowerSecondNumerators.getD i 0 := by
  by_cases hi : i < 513
  · rw [lowerSecondCoefficient, ite_eq_left hi]
    have h := LookupTree.chunkLookup_eq_getD lowerSecondTree lowerSecondTree_valid i
      (by rw [lowerSecondTree_flat, lowerSecond_length]; exact hi) (0 : ℤ)
    simpa only [lowerSecondTree_flat] using h
  · rw [lowerSecondCoefficient, ite_eq_right hi, List.getD_eq_default _ _
      (by rw [lowerSecond_length]; omega)]

/-- Chunk tree for the integer Laurent numerators of the lower endpoint’s cross quotient,
in ascending coefficient order. -/
def lowerCrossTree : LookupTree (List ℤ) :=
  (.node 8
    (.node 4
      (.node 2
        (.node 1
          (.leaf lowerCrossNumeratorsChunk0)
          (.leaf lowerCrossNumeratorsChunk1))
        (.node 1
          (.leaf lowerCrossNumeratorsChunk2)
          (.leaf lowerCrossNumeratorsChunk3)))
      (.node 2
        (.node 1
          (.leaf lowerCrossNumeratorsChunk4)
          (.leaf lowerCrossNumeratorsChunk5))
        (.node 1
          (.leaf lowerCrossNumeratorsChunk6)
          (.leaf lowerCrossNumeratorsChunk7))))
    (.node 4
      (.node 2
        (.node 1
          (.leaf lowerCrossNumeratorsChunk8)
          (.leaf lowerCrossNumeratorsChunk9))
        (.node 1
          (.leaf lowerCrossNumeratorsChunk10)
          (.leaf lowerCrossNumeratorsChunk11)))
      (.node 2
        (.node 1
          (.leaf lowerCrossNumeratorsChunk12)
          (.leaf lowerCrossNumeratorsChunk13))
        (.node 1
          (.leaf lowerCrossNumeratorsChunk14)
          (.node 1
            (.leaf lowerCrossNumeratorsChunk15)
            (.leaf lowerCrossNumeratorsChunk16))))))

/-- The tree for the lower endpoint’s cross quotient has leaves of length at most 32
and each left subtree has length 32 times its node’s split. -/
theorem lowerCrossTree_valid : LookupTree.validChunks lowerCrossTree := by decide +kernel

/-- Concatenating the leaves from left to right recovers the Laurent numerator list for
the lower endpoint’s cross quotient. -/
theorem lowerCrossTree_flat : LookupTree.flattenChunks lowerCrossTree = lowerCrossNumerators := by
  simp only [lowerCrossTree, LookupTree.flattenChunks, lowerCrossNumerators, List.append_assoc]

/-- The Laurent numerator of the lower endpoint’s cross quotient at index `i`,
read from its chunk tree for `i < 513` and zero for larger indices. -/
def lowerCrossCoefficient (i : ℕ) : ℤ :=
  if i < 513 then LookupTree.chunkLookup lowerCrossTree i 0 else 0

/-- At every natural index, the chunk evaluator for the lower endpoint’s cross quotient
agrees with numerator list lookup with default zero. -/
theorem lowerCrossCoefficient_eq (i : ℕ) :
    lowerCrossCoefficient i = lowerCrossNumerators.getD i 0 := by
  by_cases hi : i < 513
  · rw [lowerCrossCoefficient, ite_eq_left hi]
    have h := LookupTree.chunkLookup_eq_getD lowerCrossTree lowerCrossTree_valid i
      (by rw [lowerCrossTree_flat, lowerCross_length]; exact hi) (0 : ℤ)
    simpa only [lowerCrossTree_flat] using h
  · rw [lowerCrossCoefficient, ite_eq_right hi, List.getD_eq_default _ _
      (by rw [lowerCross_length]; omega)]

/-- Chunk tree for the start endpoint determinant’s integer Laurent numerators,
in increasing exponent order from −512 through 512. -/
def startDeterminantTree : LookupTree (List ℤ) :=
  (.node 16
    (.node 8
      (.node 4
        (.node 2
          (.node 1
            (.leaf startDeterminantNumeratorsChunk0)
            (.leaf startDeterminantNumeratorsChunk1))
          (.node 1
            (.leaf startDeterminantNumeratorsChunk2)
            (.leaf startDeterminantNumeratorsChunk3)))
        (.node 2
          (.node 1
            (.leaf startDeterminantNumeratorsChunk4)
            (.leaf startDeterminantNumeratorsChunk5))
          (.node 1
            (.leaf startDeterminantNumeratorsChunk6)
            (.leaf startDeterminantNumeratorsChunk7))))
      (.node 4
        (.node 2
          (.node 1
            (.leaf startDeterminantNumeratorsChunk8)
            (.leaf startDeterminantNumeratorsChunk9))
          (.node 1
            (.leaf startDeterminantNumeratorsChunk10)
            (.leaf startDeterminantNumeratorsChunk11)))
        (.node 2
          (.node 1
            (.leaf startDeterminantNumeratorsChunk12)
            (.leaf startDeterminantNumeratorsChunk13))
          (.node 1
            (.leaf startDeterminantNumeratorsChunk14)
            (.leaf startDeterminantNumeratorsChunk15)))))
    (.node 8
      (.node 4
        (.node 2
          (.node 1
            (.leaf startDeterminantNumeratorsChunk16)
            (.leaf startDeterminantNumeratorsChunk17))
          (.node 1
            (.leaf startDeterminantNumeratorsChunk18)
            (.leaf startDeterminantNumeratorsChunk19)))
        (.node 2
          (.node 1
            (.leaf startDeterminantNumeratorsChunk20)
            (.leaf startDeterminantNumeratorsChunk21))
          (.node 1
            (.leaf startDeterminantNumeratorsChunk22)
            (.leaf startDeterminantNumeratorsChunk23))))
      (.node 4
        (.node 2
          (.node 1
            (.leaf startDeterminantNumeratorsChunk24)
            (.leaf startDeterminantNumeratorsChunk25))
          (.node 1
            (.leaf startDeterminantNumeratorsChunk26)
            (.leaf startDeterminantNumeratorsChunk27)))
        (.node 2
          (.node 1
            (.leaf startDeterminantNumeratorsChunk28)
            (.leaf startDeterminantNumeratorsChunk29))
          (.node 1
            (.leaf startDeterminantNumeratorsChunk30)
            (.node 1
              (.leaf startDeterminantNumeratorsChunk31)
              (.leaf startDeterminantNumeratorsChunk32)))))))

/-- Concatenating the leaves of the start determinant tree recovers its Laurent numerator list. -/
theorem startDeterminantTree_flat :
    LookupTree.flattenChunks startDeterminantTree = startDeterminantNumerators := by
  simp only [startDeterminantTree, LookupTree.flattenChunks, startDeterminantNumerators, List.append_assoc]

/-- The start determinant tree has leaves of length at most 32, and each left subtree
has length 32 times its node’s split. -/
theorem startDeterminantTree_valid : LookupTree.validChunks startDeterminantTree := by
  decide +kernel

/-- The flattened start determinant tree has 1025 entries. -/
theorem startDeterminantTree_length : (LookupTree.flattenChunks startDeterminantTree).length = 1025 := by
  rw [startDeterminantTree_flat, startDeterminant_length]

/-- Read the start determinant’s Laurent numerator at index `i` by chunk lookup with fallback zero. -/
def startDeterminantCoefficient (i : ℕ) : ℤ :=
  LookupTree.chunkLookup startDeterminantTree i 0

/-- For `i < 1025`, chunk lookup agrees with list lookup of the start determinant’s Laurent numerator. -/
theorem startDeterminantCoefficient_getD (i : ℕ) (hi : i < 1025) :
    startDeterminantCoefficient i = startDeterminantNumerators.getD i 0 := by
  rw [startDeterminantCoefficient, LookupTree.chunkLookup_eq_getD
    startDeterminantTree startDeterminantTree_valid i
    (by rw [startDeterminantTree_length]; exact hi) 0, startDeterminantTree_flat]

/-- Chunk tree for the lower endpoint determinant’s integer Laurent numerators,
in increasing exponent order from −512 through 512. -/
def lowerDeterminantTree : LookupTree (List ℤ) :=
  (.node 16
    (.node 8
      (.node 4
        (.node 2
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk0)
            (.leaf lowerDeterminantNumeratorsChunk1))
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk2)
            (.leaf lowerDeterminantNumeratorsChunk3)))
        (.node 2
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk4)
            (.leaf lowerDeterminantNumeratorsChunk5))
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk6)
            (.leaf lowerDeterminantNumeratorsChunk7))))
      (.node 4
        (.node 2
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk8)
            (.leaf lowerDeterminantNumeratorsChunk9))
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk10)
            (.leaf lowerDeterminantNumeratorsChunk11)))
        (.node 2
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk12)
            (.leaf lowerDeterminantNumeratorsChunk13))
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk14)
            (.leaf lowerDeterminantNumeratorsChunk15)))))
    (.node 8
      (.node 4
        (.node 2
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk16)
            (.leaf lowerDeterminantNumeratorsChunk17))
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk18)
            (.leaf lowerDeterminantNumeratorsChunk19)))
        (.node 2
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk20)
            (.leaf lowerDeterminantNumeratorsChunk21))
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk22)
            (.leaf lowerDeterminantNumeratorsChunk23))))
      (.node 4
        (.node 2
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk24)
            (.leaf lowerDeterminantNumeratorsChunk25))
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk26)
            (.leaf lowerDeterminantNumeratorsChunk27)))
        (.node 2
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk28)
            (.leaf lowerDeterminantNumeratorsChunk29))
          (.node 1
            (.leaf lowerDeterminantNumeratorsChunk30)
            (.node 1
              (.leaf lowerDeterminantNumeratorsChunk31)
              (.leaf lowerDeterminantNumeratorsChunk32)))))))

/-- Concatenating the leaves of the lower determinant tree recovers its Laurent numerator list. -/
theorem lowerDeterminantTree_flat :
    LookupTree.flattenChunks lowerDeterminantTree = lowerDeterminantNumerators := by
  simp only [lowerDeterminantTree, LookupTree.flattenChunks, lowerDeterminantNumerators, List.append_assoc]

/-- The lower determinant tree has leaves of length at most 32, and each left subtree
has length 32 times its node’s split. -/
theorem lowerDeterminantTree_valid : LookupTree.validChunks lowerDeterminantTree := by
  decide +kernel

/-- The flattened lower determinant tree has 1025 entries. -/
theorem lowerDeterminantTree_length : (LookupTree.flattenChunks lowerDeterminantTree).length = 1025 := by
  rw [lowerDeterminantTree_flat, lowerDeterminant_length]

/-- Read the lower determinant’s Laurent numerator at index `i` by chunk lookup with fallback zero. -/
def lowerDeterminantCoefficient (i : ℕ) : ℤ :=
  LookupTree.chunkLookup lowerDeterminantTree i 0

/-- For `i < 1025`, chunk lookup agrees with list lookup of the lower determinant’s Laurent numerator. -/
theorem lowerDeterminantCoefficient_getD (i : ℕ) (hi : i < 1025) :
    lowerDeterminantCoefficient i = lowerDeterminantNumerators.getD i 0 := by
  rw [lowerDeterminantCoefficient, LookupTree.chunkLookup_eq_getD
    lowerDeterminantTree lowerDeterminantTree_valid i
    (by rw [lowerDeterminantTree_length]; exact hi) 0, lowerDeterminantTree_flat]

end ADMM.UnitCircle.LowerCertificate.Determinant
