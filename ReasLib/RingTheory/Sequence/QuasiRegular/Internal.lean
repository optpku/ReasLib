/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.Sequence.QuasiRegular.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Internal associated-graded model for finite sequences

This leaf owns the internal quotient presentation
`I^n M / I (I^n M)` and its canonical comparison with
`Ideal.AssociatedGraded.piece I M n`.  The standard associated-graded object remains the data owner;
the internal presentation is a thin, named bridge for constructions that need stage subtypes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

universe u v

namespace RingTheory.Sequence.QuasiRegular

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- The stage quotient `I^n M / I (I^n M)` for the internal associated-graded presentation.

The quotient is an abbreviation, so it introduces no second carrier or module instance.  The
canonical `Ideal.AssociatedGraded.piece` remains the preferred public target for reusable APIs.
-/
@[stacks 061P "internal associated-graded stage quotient"]
abbrev internalPiece (rs : List R) (n : ℕ) : Type v :=
  Ideal.AssociatedGraded.stage (Ideal.ofList rs) M n ⧸
    ((Ideal.ofList rs) • ⊤ :
      Submodule R (Ideal.AssociatedGraded.stage (Ideal.ofList rs) M n))

/-- The direct sum of the internal stage quotients.

This is a compatibility presentation only; maps intended for broad reuse should target
`Ideal.AssociatedGraded.gradedModule` and use `internalAddEquiv` when a construction needs this
presentation.
-/
@[stacks 061P "internal associated-graded direct sum"]
abbrev internal (rs : List R) : Type v :=
  DirectSum ℕ (internalPiece (M := M) rs)

end RingTheory.Sequence.QuasiRegular

end
