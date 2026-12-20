/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Flat.TorsionFree
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Lift
public import ReasLib.RingTheory.ReesAlgebra.BlowupChart.Localization
public import ReasLib.RingTheory.Smooth.DVRFactorization

/-!
# Affine Neron blowups of DVR factorizations

This file owns one affine Neron blowup chart, its maps to the source and target,
and the resulting one-step DVR factorization. Iteration and base-change APIs
live in separate leaves.

@stack 0BJ3
-/

@[expose] public section

noncomputable section

open Ideal IsLocalRing
open scoped AffineBlowupChart

universe u v w

namespace Algebra.DVR.Factorization

variable {R : Type u} {L : Type v}
variable [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [CommRing L] [IsDomain L] [IsDiscreteValuationRing L]
variable [Algebra R L] [IsExtensionOfDiscreteValuationRings R L]

/-- The image of a uniformizer of `R` belongs to the closed center. -/
@[stacks 0BJ3 "uniformizer in the closed center"]
theorem algebraMap_uniformizer_mem_closedIdeal
    {S : Algebra.DVR.Factorization R L} {π : R} (hπ : Irreducible π) :
    algebraMap R S.mid π ∈ S.closedIdeal := by
  change S.toTarget (algebraMap R S.mid π) ∈ maximalIdeal L
  rw [S.toTarget.commutes]
  exact map_nonunit (algebraMap R L) π hπ.not_isUnit

/-- The image of a uniformizer, regarded as an element of the closed center. -/
@[stacks 0BJ3 "Neron blowup parameter"]
def neronBlowupParameter
    (S : Algebra.DVR.Factorization R L) (π : R) (hπ : Irreducible π) : S.closedIdeal :=
  ⟨algebraMap R S.mid π, algebraMap_uniformizer_mem_closedIdeal hπ⟩

/-- The affine Neron blowup chart attached to a DVR factorization and a uniformizer. -/
@[stacks 0BJ3 "affine Neron blowup chart"]
abbrev NeronBlowup
    (S : Algebra.DVR.Factorization R L) (π : R) (hπ : Irreducible π) :=
  affineBlowupChart S.closedIdeal (S.neronBlowupParameter π hπ)

namespace NeronBlowup

/-- The image in the target DVR of the parameter defining the affine Neron blowup is nonzero. -/
@[stacks 0BJ3 "Neron parameter nonzero"]
theorem targetParameter_ne_zero
    (S : Algebra.DVR.Factorization R L) (π : R) (hπ : Irreducible π) :
    S.toTarget (S.neronBlowupParameter π hπ) ≠ 0 := by
  change S.toTarget (algebraMap R S.mid π) ≠ 0
  rw [S.toTarget.commutes]
  intro h
  exact hπ.ne_zero (IsExtensionOfDiscreteValuationRings.algebraMap_injective
    (h.trans (map_zero (algebraMap R L)).symm))

end NeronBlowup

namespace neronBlowupStage

end neronBlowupStage

end Algebra.DVR.Factorization
