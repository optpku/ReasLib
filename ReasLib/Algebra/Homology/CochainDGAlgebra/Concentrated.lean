/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cochain Differential Graded Algebras Concentrated in Degree Zero

This is the literal formal counterpart of regarding an ordinary algebra as a cochain
differential graded algebra: every homogeneous component away from degree zero is a zero object.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Limits

universe u

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

/-- A cochain differential graded algebra is concentrated in degree zero when every component
of nonzero degree is a zero module. -/
@[stacks 09SA "differential graded algebra concentrated in degree zero"]
def IsConcentratedInDegreeZero (A : CochainDGAlgebra R) : Prop :=
  ∀ n : ℤ, n ≠ 0 → IsZero (A.X n)

end CochainDGAlgebra
