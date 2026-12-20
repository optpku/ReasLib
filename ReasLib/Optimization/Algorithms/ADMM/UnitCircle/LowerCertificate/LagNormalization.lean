/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Polynomial.RatLaurentNormalization
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LagLaurent
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.LagData

/-!
# Laurent normalization of the lag multipliers

For each of the two blocks, the normalization sums the constant contributions,
keeps the lag terms with negated weights, and sorts by exponent. The stored
rational Laurent lists are proved equal to this normalization and evaluate to the
corresponding lag multipliers at every complex point.
-/

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.Division

open ADMM.RefinedEndpoint.Data

/-- Select the rational lag entries of a concrete block, retaining their original order. -/
def rawBlock (b : Fin 2) : List LagWeight :=
  lagWeights.filter (fun e ↦ decide (e.block = Concrete.blockOfIndex b))

/-- Collect the common rational normalization and all constant lag contributions before
the negated-coefficient lag terms of the selected block. -/
def collectedLag (b : Fin 2) : Laurent :=
  (0, omega + ((rawBlock b).map LagWeight.coefficient).sum) ::
    (rawBlock b).map (fun e ↦ (e.lag, -e.coefficient))

/-- Sort the constant-collected Laurent list of a concrete block by exponent. -/
def normalizedFromRaw (b : Fin 2) : Laurent := exponentSort (collectedLag b)

/-- Sorting the constant-collected lag terms preserves the raw Laurent multiplier
evaluation at every complex point. -/
theorem evaluate_normalizedFromRaw (b : Fin 2) (z : ℂ) :
    evaluateLaurent (normalizedFromRaw b) z = evaluateLaurent (lagLaurent b) z := by
  rw [normalizedFromRaw, exponentSort_eq, evaluateLaurent_insertionSort, collectedLag, evaluate_collectedLagTerms,
    evaluate_lagLaurent, paper_lagMultiplier_one]
  rfl

set_option maxRecDepth 8192 in
/-- The complete stored normalized list for block zero equals its sorted raw normalization. -/
theorem normalizedLag0_correct : normalizedLag0 = normalizedFromRaw 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- The complete stored normalized list for block one equals its sorted raw normalization. -/
theorem normalizedLag1_correct : normalizedLag1 = normalizedFromRaw 1 := by
  decide +kernel

/-- The normalized data evaluate to the actual multiplier in both blocks. -/
theorem evaluate_normalizedLag (b : Fin 2) (z : ℂ) :
    evaluateLaurent (normalizedLag b) z = lagMultiplier paperWeights 1 z b := by
  unfold normalizedLag
  split_ifs with hb
  · subst b
    rw [normalizedLag0_correct, evaluate_normalizedFromRaw, evaluate_lagLaurent]
  · have hb1 : b = 1 := by
      apply Fin.ext
      have hh := b.isLt
      have hne : b.val ≠ 0 := by intro h; apply hb; exact Fin.ext h
      omega
    subst b
    rw [normalizedLag1_correct, evaluate_normalizedFromRaw, evaluate_lagLaurent]

end ADMM.UnitCircle.LowerCertificate.Division
