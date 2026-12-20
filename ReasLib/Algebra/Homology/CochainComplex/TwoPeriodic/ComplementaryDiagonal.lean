/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Hom
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
import ReasLib.Algebra.Module.FiniteLength.Determinant.Exact.ThreeByThree
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Complementary diagonal two-periodic complexes

This file constructs exact two-periodic complexes whose differentials are
diagonal on complementary coordinate summands and states their determinant formula.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators

universe u

namespace CategoryTheory.TwoPeriodicEndomorphism.ComplementaryDiagonal

variable {k : Type u} [Field k]

/-- The diagonal endomorphism with entries `u` on the left summand and zero on
the right summand. -/
def phi {a b : ℕ} (u : Fin a → kˣ) : Module.End k (Fin a ⊕ Fin b → k) :=
  Matrix.toLin' (Matrix.diagonal (Sum.elim (fun i ↦ (u i : k)) (fun _ ↦ 0)))

/-- The diagonal endomorphism that is zero on the left summand and has entries
`v` on the right summand. -/
def psi {a b : ℕ} (v : Fin b → kˣ) : Module.End k (Fin a ⊕ Fin b → k) :=
  Matrix.toLin' (Matrix.diagonal (Sum.elim (fun _ ↦ 0) (fun j ↦ (v j : k))))

end CategoryTheory.TwoPeriodicEndomorphism.ComplementaryDiagonal
