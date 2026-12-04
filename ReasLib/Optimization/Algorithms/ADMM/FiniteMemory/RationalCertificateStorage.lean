/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateActions
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateLayers
import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMemoryTwoLowerEntries
import ReasLib.Data.Fin.Numerals
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Verification of rational storage matrices

The endpoint identities identify the reconstructed storage matrices with independently
tabulated rational matrices. They verify the signed cumulative sums of the supply
action, decode the packed principal blocks, and derive the off-diagonal and terminal
blocks by subtracting the preceding blocks' actions on the constant modes. These
calculations also establish symmetry of the terminal blocks.
-/

public section

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

open scoped BigOperators

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- Each tabulated prefix entry is the negative sum of the action entries through
    the given block row, including that row. -/
theorem literalPrefix_apply (i : Fin 3 × Fin 2) (j : Fin 2) :
    -(∑ t : Fin 4, if t ≤ i.1.castSucc then literalAction (t, i.2) j else 0) =
      literalPrefix i j := by
  rcases i with ⟨i, a⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, Fin.le_iff_val_le_val]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The decoded packed principal block at the upper endpoint of the memory-two
    certificate agrees with the tabulated rational block. -/
theorem upperTriangleMatrix_eq_literal : upperTriangleMatrix caseOne .upper = literalA := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num [Fin.lt_def]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated off-diagonal block is the principal prefix block minus the
    principal block acting on the two constant modes. -/
theorem literalT_apply (i : Fin 2 × Fin 2) (j : Fin 2) :
    literalPrefix (i.1.castSucc, i.2) j - (literalA * constantModes 2) i j = literalT i j := by
  rcases i with ⟨i, a⟩
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases j <;> norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated terminal block is the last prefix block minus the transpose
    of the off-diagonal block acting on the two constant modes. -/
theorem literalW_apply (i j : Fin 2) :
    literalPrefix (Fin.last 2, i) j -
      (∑ k : Fin 2 × Fin 2, literalT k i * constantModes 2 k j) = literalW i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, constantModes, Fin.last]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated storage entries are given by the block assembly with the
    transposed off-diagonal block below the principal block. -/
theorem literalP_apply (i j : Fin 3 × Fin 2) :
    (if hi : i.1 < 2 then
      if hj : j.1 < 2 then literalA (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
      else literalT (⟨i.1, hi⟩, i.2) j.2
    else if hj : j.1 < 2 then literalT (⟨j.1, hj⟩, j.2) i.2
    else literalW i.2 j.2) = literalP i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num [Fin.lt_def]

private theorem cumulativePrefix_eq_literal :
    cumulativePrefix caseOne (endpointGamma caseOne .upper) = literalPrefix := by
  ext i j
  rw [cumulativePrefix_apply, supplyConstantModes_eq_literal]
  exact literalPrefix_apply i j

private theorem storageOffDiagonal_eq_literal :
    storageOffDiagonal caseOne .upper = literalT := by
  ext i j
  rw [storageOffDiagonal_apply, cumulativePrefix_eq_literal, upperTriangleMatrix_eq_literal]
  exact literalT_apply i j

private theorem storageTerminal_eq_literal :
    storageTerminal caseOne .upper = literalW := by
  ext i j
  rw [storageTerminal_apply, cumulativePrefix_eq_literal, storageOffDiagonal_eq_literal]
  exact literalW_apply i j

/-- The reconstructed storage matrix at the upper endpoint of the memory-two
    certificate equals the independent rational table. -/
theorem storage_eq : storageMatrix caseOne .upper = literalP := by
  ext i j
  simp only [storageMatrix, upperTriangleMatrix_eq_literal, storageOffDiagonal_eq_literal,
    storageTerminal_eq_literal]
  exact literalP_apply i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The reconstructed terminal block at the upper endpoint of the memory-two
    certificate is symmetric. -/
theorem terminal_symm : (storageTerminal caseOne .upper).IsSymm := by
  rw [storageTerminal_eq_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

open scoped BigOperators

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- Each tabulated prefix entry is the negative sum of the action entries through
    the given block row, including that row. -/
theorem literalPrefix_apply (i : Fin 3 × Fin 2) (j : Fin 2) :
    -(∑ t : Fin 4, if t ≤ i.1.castSucc then literalAction (t, i.2) j else 0) =
      literalPrefix i j := by
  rcases i with ⟨i, a⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, Fin.le_iff_val_le_val]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The decoded packed principal block at the lower endpoint of the memory-two
    certificate agrees with the tabulated rational block. -/
theorem upperTriangleMatrix_eq_literal : upperTriangleMatrix caseOne .lower = literalA := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num [Fin.lt_def]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated off-diagonal block is the principal prefix block minus the
    principal block acting on the two constant modes. -/
theorem literalT_apply (i : Fin 2 × Fin 2) (j : Fin 2) :
    literalPrefix (i.1.castSucc, i.2) j - (literalA * constantModes 2) i j = literalT i j := by
  rcases i with ⟨i, a⟩
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases j <;> norm_num [Fin.sum_univ_succ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated terminal block is the last prefix block minus the transpose
    of the off-diagonal block acting on the two constant modes. -/
theorem literalW_apply (i j : Fin 2) :
    literalPrefix (Fin.last 2, i) j -
      (∑ k : Fin 2 × Fin 2, literalT k i * constantModes 2 k j) = literalW i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, constantModes, Fin.last]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated storage entries are given by the block assembly with the
    transposed off-diagonal block below the principal block. -/
theorem literalP_apply (i j : Fin 3 × Fin 2) :
    (if hi : i.1 < 2 then
      if hj : j.1 < 2 then literalA (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
      else literalT (⟨i.1, hi⟩, i.2) j.2
    else if hj : j.1 < 2 then literalT (⟨j.1, hj⟩, j.2) i.2
    else literalW i.2 j.2) = literalP i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num [Fin.lt_def]

private theorem cumulativePrefix_eq_literal :
    cumulativePrefix caseOne (endpointGamma caseOne .lower) = literalPrefix := by
  ext i j
  rw [cumulativePrefix_apply, supplyConstantModes_eq_literal]
  exact literalPrefix_apply i j

private theorem storageOffDiagonal_eq_literal :
    storageOffDiagonal caseOne .lower = literalT := by
  ext i j
  rw [storageOffDiagonal_apply, cumulativePrefix_eq_literal, upperTriangleMatrix_eq_literal]
  exact literalT_apply i j

private theorem storageTerminal_eq_literal :
    storageTerminal caseOne .lower = literalW := by
  ext i j
  rw [storageTerminal_apply, cumulativePrefix_eq_literal, storageOffDiagonal_eq_literal]
  exact literalW_apply i j

/-- The reconstructed storage matrix at the lower endpoint of the memory-two
    certificate equals the independent rational table. -/
theorem storage_eq : storageMatrix caseOne .lower = literalP := by
  ext i j
  simp only [storageMatrix, upperTriangleMatrix_eq_literal, storageOffDiagonal_eq_literal,
    storageTerminal_eq_literal]
  exact literalP_apply i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The reconstructed terminal block at the lower endpoint of the memory-two
    certificate is symmetric. -/
theorem terminal_symm : (storageTerminal caseOne .lower).IsSymm := by
  rw [storageTerminal_eq_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseOne.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

open scoped BigOperators

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- Each tabulated lower-endpoint prefix entry is the negative sum of the
    action entries through the given block row, including that row. -/
theorem literalPrefix_apply (i : Fin 9 × Fin 2) (j : Fin 2) :
    -(∑ t : Fin 10, if t ≤ i.1.castSucc then literalAction (t, i.2) j else 0) =
      literalPrefix i j := by
  rcases i with ⟨i, a⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ, Fin.le_iff_val_le_val] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The decoded packed principal block at the lower endpoint of the
    memory-eight certificate equals the tabulated rational block. -/
theorem upperTriangleMatrix_eq_literal : upperTriangleMatrix caseFour .lower = literalA := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated lower-endpoint off-diagonal block is the principal prefix
    block minus the principal block acting on the two constant modes. -/
theorem literalT_apply (i : Fin 8 × Fin 2) (j : Fin 2) :
    literalPrefix (i.1.castSucc, i.2) j - (literalA * constantModes 8) i j = literalT i j := by
  rcases i with ⟨i, a⟩
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated lower-endpoint terminal block is the last prefix block minus
    the transpose of the off-diagonal block acting on the two constant modes. -/
theorem literalW_apply (i j : Fin 2) :
    literalPrefix (Fin.last 8, i) j -
      (∑ k : Fin 8 × Fin 2, literalT k i * constantModes 8 k j) = literalW i j := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Fintype.sum_prod_type, Fin.sum_univ_succ, constantModes_apply,
      show (Fin.last 8 : Fin 9) = 8 from rfl] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated lower-endpoint storage entries are given by the block
    assembly with the transposed off-diagonal block below the principal block. -/
theorem literalP_apply (i j : Fin 9 × Fin 2) :
    (if hi : i.1 < 8 then
      if hj : j.1 < 8 then literalA (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
      else literalT (⟨i.1, hi⟩, i.2) j.2
    else if hj : j.1 < 8 then literalT (⟨j.1, hj⟩, j.2) i.2
    else literalW i.2 j.2) = literalP i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def] <;> norm_num

private theorem cumulativePrefix_eq_literal :
    cumulativePrefix caseFour (endpointGamma caseFour .lower) = literalPrefix := by
  ext i j
  rw [cumulativePrefix_apply, supplyConstantModes_eq_literal]
  exact literalPrefix_apply i j

private theorem storageOffDiagonal_eq_literal :
    storageOffDiagonal caseFour .lower = literalT := by
  ext i j
  rw [storageOffDiagonal_apply, cumulativePrefix_eq_literal, upperTriangleMatrix_eq_literal]
  exact literalT_apply i j

private theorem storageTerminal_eq_literal :
    storageTerminal caseFour .lower = literalW := by
  ext i j
  rw [storageTerminal_apply, cumulativePrefix_eq_literal, storageOffDiagonal_eq_literal]
  exact literalW_apply i j

/-- The reconstructed storage matrix at the lower endpoint of the memory-eight
    certificate equals the independent rational table. -/
theorem storage_eq : storageMatrix caseFour .lower = literalP := by
  ext i j
  simp only [storageMatrix, upperTriangleMatrix_eq_literal, storageOffDiagonal_eq_literal,
    storageTerminal_eq_literal]
  exact literalP_apply i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The reconstructed terminal block at the lower endpoint of the memory-eight
    certificate is symmetric. -/
theorem terminal_symm : (storageTerminal caseFour .lower).IsSymm := by
  rw [storageTerminal_eq_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]


end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

open scoped BigOperators

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- Each tabulated upper-endpoint prefix entry is the negative sum of the
    action entries through the given block row, including that row. -/
theorem literalPrefix_apply (i : Fin 9 × Fin 2) (j : Fin 2) :
    -(∑ t : Fin 10, if t ≤ i.1.castSucc then literalAction (t, i.2) j else 0) =
      literalPrefix i j := by
  rcases i with ⟨i, a⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ, Fin.le_iff_val_le_val] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The decoded packed principal block at the upper endpoint of the
    memory-eight certificate for [187/100, 47/25] equals the tabulated rational block. -/
theorem upperTriangleMatrix_eq_literal : upperTriangleMatrix caseThree .upper = literalA := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated upper-endpoint off-diagonal block is the principal prefix
    block minus the principal block acting on the two constant modes. -/
theorem literalT_apply (i : Fin 8 × Fin 2) (j : Fin 2) :
    literalPrefix (i.1.castSucc, i.2) j - (literalA * constantModes 8) i j = literalT i j := by
  rcases i with ⟨i, a⟩
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated upper-endpoint terminal block is the last prefix block minus
    the transpose of the off-diagonal block acting on the two constant modes. -/
theorem literalW_apply (i j : Fin 2) :
    literalPrefix (Fin.last 8, i) j -
      (∑ k : Fin 8 × Fin 2, literalT k i * constantModes 8 k j) = literalW i j := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Fintype.sum_prod_type, Fin.sum_univ_succ, constantModes_apply,
      show (Fin.last 8 : Fin 9) = 8 from rfl] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated upper-endpoint storage entries are given by the block
    assembly with the transposed off-diagonal block below the principal block. -/
theorem literalP_apply (i j : Fin 9 × Fin 2) :
    (if hi : i.1 < 8 then
      if hj : j.1 < 8 then literalA (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
      else literalT (⟨i.1, hi⟩, i.2) j.2
    else if hj : j.1 < 8 then literalT (⟨j.1, hj⟩, j.2) i.2
    else literalW i.2 j.2) = literalP i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def] <;> norm_num

private theorem cumulativePrefix_eq_literal :
    cumulativePrefix caseThree (endpointGamma caseThree .upper) = literalPrefix := by
  ext i j
  rw [cumulativePrefix_apply, supplyConstantModes_eq_literal]
  exact literalPrefix_apply i j

private theorem storageOffDiagonal_eq_literal :
    storageOffDiagonal caseThree .upper = literalT := by
  ext i j
  rw [storageOffDiagonal_apply, cumulativePrefix_eq_literal, upperTriangleMatrix_eq_literal]
  exact literalT_apply i j

private theorem storageTerminal_eq_literal :
    storageTerminal caseThree .upper = literalW := by
  ext i j
  rw [storageTerminal_apply, cumulativePrefix_eq_literal, storageOffDiagonal_eq_literal]
  exact literalW_apply i j

/-- The reconstructed storage matrix at the upper endpoint of the memory-eight
    certificate equals the independent rational table. -/
theorem storage_eq : storageMatrix caseThree .upper = literalP := by
  ext i j
  simp only [storageMatrix, upperTriangleMatrix_eq_literal, storageOffDiagonal_eq_literal,
    storageTerminal_eq_literal]
  exact literalP_apply i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The reconstructed terminal block at the upper endpoint of the memory-eight
    certificate is symmetric. -/
theorem terminal_symm : (storageTerminal caseThree .upper).IsSymm := by
  rw [storageTerminal_eq_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

open scoped BigOperators
open Pilot (literalAction literalPrefix literalA literalT literalW literalP)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- Each tabulated prefix entry at the upper endpoint `377/200` is the negative sum
    of the action entries through the given block row, including that row. -/
theorem literalPrefix_apply (i : Fin 9 × Fin 2) (j : Fin 2) :
    -(∑ t : Fin 10, if t ≤ i.1.castSucc then literalAction (t, i.2) j else 0) =
      literalPrefix i j := by
  rcases i with ⟨i, a⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ, Fin.le_iff_val_le_val] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The decoded packed principal block at the upper endpoint of the
    memory-eight certificate for [47/25, 377/200] equals the tabulated rational block. -/
theorem upperTriangleMatrix_eq_literal : upperTriangleMatrix caseFour .upper = literalA := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated off-diagonal block at `377/200` is the principal prefix block
    minus the principal block acting on the two constant modes. -/
theorem literalT_apply (i : Fin 8 × Fin 2) (j : Fin 2) :
    literalPrefix (i.1.castSucc, i.2) j - (literalA * constantModes 8) i j = literalT i j := by
  rcases i with ⟨i, a⟩
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated terminal block at `377/200` is the last prefix block minus
    the transpose of the off-diagonal block acting on the two constant modes. -/
theorem literalW_apply (i j : Fin 2) :
    literalPrefix (Fin.last 8, i) j -
      (∑ k : Fin 8 × Fin 2, literalT k i * constantModes 8 k j) = literalW i j := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Fintype.sum_prod_type, Fin.sum_univ_succ, constantModes_apply,
      show (Fin.last 8 : Fin 9) = 8 from rfl] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated storage entries at `377/200` are given by the block
    assembly with the transposed off-diagonal block below the principal block. -/
theorem literalP_apply (i j : Fin 9 × Fin 2) :
    (if hi : i.1 < 8 then
      if hj : j.1 < 8 then literalA (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
      else literalT (⟨i.1, hi⟩, i.2) j.2
    else if hj : j.1 < 8 then literalT (⟨j.1, hj⟩, j.2) i.2
    else literalW i.2 j.2) = literalP i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def]

private theorem cumulativePrefix_eq_literal :
    cumulativePrefix caseFour (endpointGamma caseFour .upper) = literalPrefix := by
  ext i j
  rw [cumulativePrefix_apply, supplyConstantModes_eq_literal]
  exact literalPrefix_apply i j

private theorem storageOffDiagonal_eq_literal :
    storageOffDiagonal caseFour .upper = literalT := by
  ext i j
  rw [storageOffDiagonal_apply, cumulativePrefix_eq_literal, upperTriangleMatrix_eq_literal]
  exact literalT_apply i j

private theorem storageTerminal_eq_literal :
    storageTerminal caseFour .upper = literalW := by
  ext i j
  rw [storageTerminal_apply, cumulativePrefix_eq_literal, storageOffDiagonal_eq_literal]
  exact literalW_apply i j

/-- At the upper endpoint `377/200` of the memory-eight certificate, the reconstructed
storage matrix equals its rational table if the supply action on the two constant modes
equals its rational action table. -/
theorem storage_eq_of_action
    (ha : supplyConstantModes caseFour (endpointGamma caseFour .upper) = literalAction) :
    storageMatrix caseFour .upper = literalP := by
  have hp := Pilot.cumulativePrefix_eq_literal ha literalPrefix_apply
  have ht := Pilot.storageOffDiagonal_eq_literal hp upperTriangleMatrix_eq_literal literalT_apply
  have hw := Pilot.storageTerminal_eq_literal hp ht literalW_apply
  exact Pilot.storageMatrix_eq_literal upperTriangleMatrix_eq_literal ht hw literalP_apply

/-- The reconstructed storage matrix at the upper endpoint `377/200` of the memory-eight
    certificate equals the independent rational table. -/
theorem storage_eq : storageMatrix caseFour .upper = literalP := by
  ext i j
  simp only [storageMatrix, upperTriangleMatrix_eq_literal, storageOffDiagonal_eq_literal,
    storageTerminal_eq_literal]
  exact literalP_apply i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The reconstructed terminal block at the upper endpoint `377/200` of the memory-eight
    certificate is symmetric. -/
theorem terminal_symm : (storageTerminal caseFour .upper).IsSymm := by
  rw [storageTerminal_eq_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseFour.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

open scoped BigOperators

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- Each tabulated lower-endpoint prefix entry is the negative sum of the
    action entries through the given block row, including that row. -/
theorem literalPrefix_apply (i : Fin 9 × Fin 2) (j : Fin 2) :
    -(∑ t : Fin 10, if t ≤ i.1.castSucc then literalAction (t, i.2) j else 0) =
      literalPrefix i j := by
  rcases i with ⟨i, a⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ, Fin.le_iff_val_le_val] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The decoded packed principal block at the lower endpoint `187/100` of the
    memory-eight certificate for [187/100, 47/25] equals the tabulated rational block. -/
theorem upperTriangleMatrix_eq_literal : upperTriangleMatrix caseThree .lower = literalA := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated lower-endpoint off-diagonal block is the principal prefix
    block minus the principal block acting on the two constant modes. -/
theorem literalT_apply (i : Fin 8 × Fin 2) (j : Fin 2) :
    literalPrefix (i.1.castSucc, i.2) j - (literalA * constantModes 8) i j = literalT i j := by
  rcases i with ⟨i, a⟩
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated lower-endpoint terminal block is the last prefix block minus
    the transpose of the off-diagonal block acting on the two constant modes. -/
theorem literalW_apply (i j : Fin 2) :
    literalPrefix (Fin.last 8, i) j -
      (∑ k : Fin 8 × Fin 2, literalT k i * constantModes 8 k j) = literalW i j := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Fintype.sum_prod_type, Fin.sum_univ_succ, constantModes_apply,
      show (Fin.last 8 : Fin 9) = 8 from rfl] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated lower-endpoint storage entries are given by the block
    assembly with the transposed off-diagonal block below the principal block. -/
theorem literalP_apply (i j : Fin 9 × Fin 2) :
    (if hi : i.1 < 8 then
      if hj : j.1 < 8 then literalA (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
      else literalT (⟨i.1, hi⟩, i.2) j.2
    else if hj : j.1 < 8 then literalT (⟨j.1, hj⟩, j.2) i.2
    else literalW i.2 j.2) = literalP i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def]

private theorem cumulativePrefix_eq_literal :
    cumulativePrefix caseThree (endpointGamma caseThree .lower) = literalPrefix := by
  ext i j
  rw [cumulativePrefix_apply, supplyConstantModes_eq_literal]
  exact literalPrefix_apply i j

private theorem storageOffDiagonal_eq_literal :
    storageOffDiagonal caseThree .lower = literalT := by
  ext i j
  rw [storageOffDiagonal_apply, cumulativePrefix_eq_literal, upperTriangleMatrix_eq_literal]
  exact literalT_apply i j

private theorem storageTerminal_eq_literal :
    storageTerminal caseThree .lower = literalW := by
  ext i j
  rw [storageTerminal_apply, cumulativePrefix_eq_literal, storageOffDiagonal_eq_literal]
  exact literalW_apply i j

/-- The reconstructed storage matrix at the lower endpoint `187/100` of the memory-eight
    certificate equals the independent rational table. -/
theorem storage_eq : storageMatrix caseThree .lower = literalP := by
  ext i j
  simp only [storageMatrix, upperTriangleMatrix_eq_literal, storageOffDiagonal_eq_literal,
    storageTerminal_eq_literal]
  exact literalP_apply i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The reconstructed terminal block at the lower endpoint `187/100` of the memory-eight
    certificate is symmetric. -/
theorem terminal_symm : (storageTerminal caseThree .lower).IsSymm := by
  rw [storageTerminal_eq_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseThree.Lower.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge

open scoped BigOperators

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- Each tabulated upper-endpoint prefix entry is the negative sum of the
    action entries through the given block row, including that row. -/
theorem literalPrefix_apply (i : Fin 7 × Fin 2) (j : Fin 2) :
    -(∑ t : Fin 8, if t ≤ i.1.castSucc then literalAction (t, i.2) j else 0) =
      literalPrefix i j := by
  rcases i with ⟨i, a⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ, Fin.le_iff_val_le_val] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The decoded packed principal block at the upper endpoint `187/100` of the
    memory-six certificate equals the tabulated rational block. -/
theorem upperTriangleMatrix_eq_literal : upperTriangleMatrix caseTwo .upper = literalA := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated upper-endpoint off-diagonal block is the principal prefix
    block minus the principal block acting on the two constant modes. -/
theorem literalT_apply (i : Fin 6 × Fin 2) (j : Fin 2) :
    literalPrefix (i.1.castSucc, i.2) j - (literalA * constantModes 6) i j = literalT i j := by
  rcases i with ⟨i, a⟩
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated upper-endpoint terminal block is the last prefix block minus
    the transpose of the off-diagonal block acting on the two constant modes. -/
theorem literalW_apply (i j : Fin 2) :
    literalPrefix (Fin.last 6, i) j -
      (∑ k : Fin 6 × Fin 2, literalT k i * constantModes 6 k j) = literalW i j := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Fintype.sum_prod_type, Fin.sum_univ_succ, constantModes_apply,
      show (Fin.last 6 : Fin 7) = 6 from rfl] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated upper-endpoint storage entries are given by the block
    assembly with the transposed off-diagonal block below the principal block. -/
theorem literalP_apply (i j : Fin 7 × Fin 2) :
    (if hi : i.1 < 6 then
      if hj : j.1 < 6 then literalA (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
      else literalT (⟨i.1, hi⟩, i.2) j.2
    else if hj : j.1 < 6 then literalT (⟨j.1, hj⟩, j.2) i.2
    else literalW i.2 j.2) = literalP i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def]

private theorem cumulativePrefix_eq_literal :
    cumulativePrefix caseTwo (endpointGamma caseTwo .upper) = literalPrefix := by
  ext i j
  rw [cumulativePrefix_apply, supplyConstantModes_eq_literal]
  exact literalPrefix_apply i j

private theorem storageOffDiagonal_eq_literal :
    storageOffDiagonal caseTwo .upper = literalT := by
  ext i j
  rw [storageOffDiagonal_apply, cumulativePrefix_eq_literal, upperTriangleMatrix_eq_literal]
  exact literalT_apply i j

private theorem storageTerminal_eq_literal :
    storageTerminal caseTwo .upper = literalW := by
  ext i j
  rw [storageTerminal_apply, cumulativePrefix_eq_literal, storageOffDiagonal_eq_literal]
  exact literalW_apply i j

/-- The reconstructed storage matrix at the upper endpoint of the memory-six
    certificate equals the independent rational table. -/
theorem storage_eq : storageMatrix caseTwo .upper = literalP := by
  ext i j
  simp only [storageMatrix, upperTriangleMatrix_eq_literal, storageOffDiagonal_eq_literal,
    storageTerminal_eq_literal]
  exact literalP_apply i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The reconstructed terminal block at the upper endpoint of the memory-six
    certificate is symmetric. -/
theorem terminal_symm : (storageTerminal caseTwo .upper).IsSymm := by
  rw [storageTerminal_eq_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Upper.MatrixBridge

namespace ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge

open scoped BigOperators

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- Each tabulated lower-endpoint prefix entry is the negative sum of the
    action entries through the given block row, including that row. -/
theorem literalPrefix_apply (i : Fin 7 × Fin 2) (j : Fin 2) :
    -(∑ t : Fin 8, if t ≤ i.1.castSucc then literalAction (t, i.2) j else 0) =
      literalPrefix i j := by
  rcases i with ⟨i, a⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ, Fin.le_iff_val_le_val] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The decoded packed principal block at the lower endpoint `17/10` of the
    memory-six certificate equals the tabulated rational block. -/
theorem upperTriangleMatrix_eq_literal : upperTriangleMatrix caseTwo .lower = literalA := by
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated lower-endpoint off-diagonal block is the principal prefix
    block minus the principal block acting on the two constant modes. -/
theorem literalT_apply (i : Fin 6 × Fin 2) (j : Fin 2) :
    literalPrefix (i.1.castSucc, i.2) j - (literalA * constantModes 6) i j = literalT i j := by
  rcases i with ⟨i, a⟩
  rw [mul_constantModes]
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp (disch := decide) [Fin.sum_univ_succ] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated lower-endpoint terminal block is the last prefix block minus
    the transpose of the off-diagonal block acting on the two constant modes. -/
theorem literalW_apply (i j : Fin 2) :
    literalPrefix (Fin.last 6, i) j -
      (∑ k : Fin 6 × Fin 2, literalT k i * constantModes 6 k j) = literalW i j := by
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Fintype.sum_prod_type, Fin.sum_univ_succ, constantModes_apply,
      show (Fin.last 6 : Fin 7) = 6 from rfl] <;> norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The tabulated lower-endpoint storage entries are given by the block
    assembly with the transposed off-diagonal block below the principal block. -/
theorem literalP_apply (i j : Fin 7 × Fin 2) :
    (if hi : i.1 < 6 then
      if hj : j.1 < 6 then literalA (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
      else literalT (⟨i.1, hi⟩, i.2) j.2
    else if hj : j.1 < 6 then literalT (⟨j.1, hj⟩, j.2) i.2
    else literalW i.2 j.2) = literalP i j := by
  rcases i with ⟨i, a⟩
  rcases j with ⟨j, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp (disch := decide) [Fin.lt_def]

private theorem cumulativePrefix_eq_literal :
    cumulativePrefix caseTwo (endpointGamma caseTwo .lower) = literalPrefix := by
  ext i j
  rw [cumulativePrefix_apply, supplyConstantModes_eq_literal]
  exact literalPrefix_apply i j

private theorem storageOffDiagonal_eq_literal :
    storageOffDiagonal caseTwo .lower = literalT := by
  ext i j
  rw [storageOffDiagonal_apply, cumulativePrefix_eq_literal, upperTriangleMatrix_eq_literal]
  exact literalT_apply i j

private theorem storageTerminal_eq_literal :
    storageTerminal caseTwo .lower = literalW := by
  ext i j
  rw [storageTerminal_apply, cumulativePrefix_eq_literal, storageOffDiagonal_eq_literal]
  exact literalW_apply i j

/-- The reconstructed storage matrix at the lower endpoint of the memory-six
    certificate equals the independent rational table. -/
theorem storage_eq : storageMatrix caseTwo .lower = literalP := by
  ext i j
  simp only [storageMatrix, upperTriangleMatrix_eq_literal, storageOffDiagonal_eq_literal,
    storageTerminal_eq_literal]
  exact literalP_apply i j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
set_option linter.unusedSimpArgs false in
/-- The reconstructed terminal block at the lower endpoint of the memory-six
    certificate is symmetric. -/
theorem terminal_symm : (storageTerminal caseTwo .lower).IsSymm := by
  rw [storageTerminal_eq_literal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.transpose_apply]

end ADMM.FiniteMemory.Reconstruction.RationalCertificates.CaseTwo.Lower.MatrixBridge
