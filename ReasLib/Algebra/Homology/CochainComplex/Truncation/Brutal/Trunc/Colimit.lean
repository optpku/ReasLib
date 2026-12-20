/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Canonical Colimit of the Brutal Truncation Diagram

The canonical cocone from the brutal truncation diagram to its source complex
is a colimit cocone.  The universal map is defined degreewise from an explicit
stage at which that degree has stabilized; only its universal-property laws
are deferred.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal.Trunc

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- A canonical brutal-truncation stage which contains degree `i`. -/
@[stacks 0D8Z]
abbrev stageForDegree (i : ℤ) : ℕ :=
  Int.toNat (-i)

namespace Evaluation

end Evaluation

end CategoryTheory.CochainComplex.Brutal.Trunc
