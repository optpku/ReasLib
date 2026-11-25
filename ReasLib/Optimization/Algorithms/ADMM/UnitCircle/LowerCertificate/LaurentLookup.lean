module

public import ReasLib.Data.Tree.ChunkLookup
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LaurentNumerators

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
  · rw [diagonalCoefficient, if_pos hi]
    have h := LookupTree.chunkLookup_eq_getD diagonalTree diagonalTree_valid i
      (by rw [diagonalTree_flat, diagonal_length]; exact hi) (0 : ℤ)
    simpa only [diagonalTree_flat] using h
  · rw [diagonalCoefficient, if_neg hi, List.getD_eq_default _ _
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
  · rw [startSecondCoefficient, if_pos hi]
    have h := LookupTree.chunkLookup_eq_getD startSecondTree startSecondTree_valid i
      (by rw [startSecondTree_flat, startSecond_length]; exact hi) (0 : ℤ)
    simpa only [startSecondTree_flat] using h
  · rw [startSecondCoefficient, if_neg hi, List.getD_eq_default _ _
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
  · rw [startCrossCoefficient, if_pos hi]
    have h := LookupTree.chunkLookup_eq_getD startCrossTree startCrossTree_valid i
      (by rw [startCrossTree_flat, startCross_length]; exact hi) (0 : ℤ)
    simpa only [startCrossTree_flat] using h
  · rw [startCrossCoefficient, if_neg hi, List.getD_eq_default _ _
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
  · rw [lowerSecondCoefficient, if_pos hi]
    have h := LookupTree.chunkLookup_eq_getD lowerSecondTree lowerSecondTree_valid i
      (by rw [lowerSecondTree_flat, lowerSecond_length]; exact hi) (0 : ℤ)
    simpa only [lowerSecondTree_flat] using h
  · rw [lowerSecondCoefficient, if_neg hi, List.getD_eq_default _ _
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
  · rw [lowerCrossCoefficient, if_pos hi]
    have h := LookupTree.chunkLookup_eq_getD lowerCrossTree lowerCrossTree_valid i
      (by rw [lowerCrossTree_flat, lowerCross_length]; exact hi) (0 : ℤ)
    simpa only [lowerCrossTree_flat] using h
  · rw [lowerCrossCoefficient, if_neg hi, List.getD_eq_default _ _
      (by rw [lowerCross_length]; omega)]

end ADMM.UnitCircle.LowerCertificate.Determinant
