/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.GradedObject
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback-pushforward adjunction for graded modules on ringed sites

Module pullback and pushforward extend pointwise to graded objects.  This file owns the resulting
functors, their Hom equivalence, and the graded adjunction.  The grading type is arbitrary; the
integer-graded statement used in Chapter 24 is a specialization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace RingedSite.Hom

namespace Graded

end Graded

end RingedSite.Hom
