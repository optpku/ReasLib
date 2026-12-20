/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.CategoryTheory.Abelian.CohomologicalDimension
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomological Dimension and Unbounded Cochain Complexes

This file owns the complex-level convergence condition and dimension-lowering replacement
theorems associated with a cohomological-dimension function.  The categorical axioms on the
function itself live in `ReasLib.CategoryTheory.Abelian.CohomologicalDimension`.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CochainComplex.ShiftedDimension

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The shifted dimensions of `K` tend to `-∞` in negative degrees when every integer bound
eventually bounds `n + d (K.X n)`.  The natural-number witness also records that the relevant
values of `d` are finite. -/
@[stacks 07K6]
def TendstoNegInf (K : CochainComplex A ℤ) (d : A → WithTop ℕ) : Prop :=
  ∀ N : ℤ, ∃ n₀ : ℤ, ∀ n ≤ n₀,
    ∃ m : ℕ, d (K.X n) = m ∧ n + m ≤ N

namespace TendstoNegInf

variable {d : A → WithTop ℕ} {K L : CochainComplex A ℤ}

end TendstoNegInf

end CochainComplex.ShiftedDimension
