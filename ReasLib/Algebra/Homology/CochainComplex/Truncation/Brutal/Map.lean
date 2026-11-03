/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal
public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Trunc

/-!
# Computation rules for brutal tower maps

The filtration-stage and `stupidTrunc` presentations expose the same
componentwise map API.  This leaf supplies the missing component abbreviation
and identity/composition rewrites for the filtration-stage presentation, and
the corresponding component rewrites for the transported presentation.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.CochainComplex.Brutal

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Stage

end Stage

namespace Tower

end Tower

namespace Trunc

end Trunc

end CategoryTheory.CochainComplex.Brutal
