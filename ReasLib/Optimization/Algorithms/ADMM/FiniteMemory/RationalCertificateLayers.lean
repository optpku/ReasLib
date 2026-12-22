/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Qiming Dai
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalMatrixAssembly
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateMatrices
public import ReasLib.Optimization.Algorithms.ADMM.FiniteMemory.RationalCertificateData
import Mathlib.Tactic.SimpRw

/-!
# Upper-endpoint reconstruction of the memory-eight certificate

These lemmas reduce matrix identities for the rational pilot certificate to entrywise
checks. The supply matrix acts on the two constant modes, and the negated inclusive
prefix sums of that action determine the off-diagonal and terminal storage blocks
once the principal block is fixed. The assembled storage matrix and interpolation
weights then give an entrywise criterion for identifying the lower certificate matrix
with its candidate.
-/

public section

open scoped BigOperators

namespace ADMM.FiniteMemory.Reconstruction.Pilot

open MatrixAssembly

/-- At the upper endpoint, the lower matrix equals the candidate if the storage matrix and
interpolation weights match their literals and the resulting entry formula matches the candidate. -/
theorem lowerMatrix_eq_candidate
    (hP : storageMatrix caseData .upper = literalP)
    (hmu : ∀ b a d, reconstructMu caseData b a d = RationalCertificates.CaseFour.InterpolationWeights.literalMu b a d)
    (hentries : ∀ i j : Fin 9 × Fin 2,
      (literalP i j + literalP j i) / 2 -
        (∑ b : Block, ∑ a : Option (Fin 8), ∑ d : Option (Fin 8),
          RationalCertificates.CaseFour.InterpolationWeights.literalMu b a d * interpolationEntry (endpointGamma caseData .upper) b a d i j) -
        caseData.zeta * currentPairMatrix 8 i j = candidateK i j) :
    lowerMatrix caseData .upper = candidateK := by
  ext i j
  rw [lowerMatrix_factored, hP]
  simp_rw [hmu]
  exact hentries i j

/-- At the upper endpoint, the supply action on the constant modes equals its literal if the
supply matrix matches its literal and the literal product gives the stated action. -/
theorem supplyConstantModes_eq_literal
    (hQ : supplyMatrix caseData (endpointGamma caseData .upper) = literalQ)
    (haction : literalQ * constantModes 10 = literalAction) :
    supplyConstantModes caseData (endpointGamma caseData .upper) = literalAction := by
  rw [supplyConstantModes, hQ, haction]

/-- At the upper endpoint, the cumulative prefix equals its literal if the constant-mode action
matches its literal and the signed inclusive prefix sums give the stated entries. -/
theorem cumulativePrefix_eq_literal
    (hact : supplyConstantModes caseData (endpointGamma caseData .upper) = literalAction)
    (hprefix : ∀ i : Fin 9 × Fin 2, ∀ j : Fin 2,
      -(∑ t : Fin 10, if t ≤ i.1.castSucc then literalAction (t, i.2) j else 0) =
        literalPrefix i j) :
    cumulativePrefix caseData (endpointGamma caseData .upper) = literalPrefix := by
  ext i j
  rw [cumulativePrefix_apply, hact]
  exact hprefix i j

/-- At the upper endpoint, the off-diagonal storage block equals its literal if the prefix and
principal block match their literals and the prefix minus the principal action gives the stated entries. -/
theorem storageOffDiagonal_eq_literal
    (hprefix : cumulativePrefix caseData (endpointGamma caseData .upper) = literalPrefix)
    (hA : upperTriangleMatrix caseData .upper = literalA)
    (hT : ∀ i : Fin 8 × Fin 2, ∀ j : Fin 2,
      literalPrefix (i.1.castSucc, i.2) j - (literalA * constantModes 8) i j = literalT i j) :
    storageOffDiagonal caseData .upper = literalT := by
  ext i j
  rw [storageOffDiagonal_apply, hprefix, hA]
  exact hT i j

/-- At the upper endpoint, the terminal storage block equals its literal if the prefix and
off-diagonal block match their literals and the last prefix row minus the transposed
off-diagonal action gives the stated entries. -/
theorem storageTerminal_eq_literal
    (hprefix : cumulativePrefix caseData (endpointGamma caseData .upper) = literalPrefix)
    (hT : storageOffDiagonal caseData .upper = literalT)
    (hW : ∀ i j : Fin 2,
      literalPrefix (Fin.last 8, i) j -
        (∑ k : Fin 8 × Fin 2, literalT k i * constantModes 8 k j) = literalW i j) :
    storageTerminal caseData .upper = literalW := by
  ext i j
  rw [storageTerminal_apply, hprefix, hT]
  exact hW i j

/-- At the upper endpoint, the storage matrix equals its literal if the principal, off-diagonal
and terminal blocks match their literals and their block lookup gives the stated entries. -/
theorem storageMatrix_eq_literal
    (hA : upperTriangleMatrix caseData .upper = literalA)
    (hT : storageOffDiagonal caseData .upper = literalT)
    (hW : storageTerminal caseData .upper = literalW)
    (hP : ∀ i j : Fin 9 × Fin 2,
      (if hi : i.1 < 8 then
        if hj : j.1 < 8 then literalA (⟨i.1, hi⟩, i.2) (⟨j.1, hj⟩, j.2)
        else literalT (⟨i.1, hi⟩, i.2) j.2
      else if hj : j.1 < 8 then literalT (⟨j.1, hj⟩, j.2) i.2
      else literalW i.2 j.2) = literalP i j) :
    storageMatrix caseData .upper = literalP := by
  ext i j
  simp only [storageMatrix, hA, hT, hW]
  exact hP i j

end ADMM.FiniteMemory.Reconstruction.Pilot
