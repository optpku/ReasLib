/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.RingTheory.Filtration
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass
import Mathlib.Tactic.CrossRefAttribute

/-!
# Associated graded objects of ideal filtrations

This file attaches the successive quotients, their direct sum, and its canonical external grading
to an arbitrary ideal filtration. These constructions depend only on the filtration; applications
such as inverse-limit filtrations belong in separate files.
-/

@[expose] public section

noncomputable section

universe u v

namespace Ideal.Filtration

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable {I : Ideal R}

/-- The degree-`n` quotient `Fⁿ / Fⁿ⁺¹` of an ideal filtration. -/
@[stacks 0GYM "graded piece of an ideal filtration"]
abbrev gradedPiece (F : I.Filtration M) (n : ℕ) : Type v :=
  F.N n ⧸ (F.N (n + 1)).submoduleOf (F.N n)

/-- The direct sum of the successive quotients of an ideal filtration. -/
@[stacks 0GYM "associated graded object of an ideal filtration"]
abbrev associatedGraded (F : I.Filtration M) : Type v :=
  DirectSum ℕ F.gradedPiece

namespace AssociatedGraded

end AssociatedGraded

end Ideal.Filtration
