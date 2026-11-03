/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import ReasLib.CategoryTheory.Homology.ShiftedDifferentialObject.Iteration
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Shifted
public import ReasLib.Data.PNat.Int

/-!
# Unit-Shifted Spectral Sequences

This module unfolds a shifted spectral sequence with constant translation `X ↦ X⟦1⟧` into a
mathlib spectral sequence of cochain complexes indexed by all integral shifts.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasShift A ℤ]

namespace ShiftedSpectralSequence

open ShiftedDifferentialObject
open ShiftedDifferentialObject.Iteration

variable (S : ShiftedSpectralSequence
  (fun _ : ℕ+ ↦ (shiftFunctor A (1 : ℤ)).asEquivalence))

end ShiftedSpectralSequence

end CategoryTheory
