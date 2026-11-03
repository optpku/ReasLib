/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import ReasLib.CategoryTheory.Filtered.SpanCocones

/-!
# Counterexamples for weak filtered-colimit comparison properties

These existence statements isolate the sharp failures that remain when the
usual filteredness hypotheses are weakened. The positive comparison API is
owned by `Filtered.ColimitComparisons`; this leaf records the two independent
negative boundaries needed by later applications.
-/

@[expose] public section

open CategoryTheory

universe w v u

noncomputable section

namespace CategoryTheory.Limits

namespace prodComparison.colim

/- Proof strategy: take `J` to be `WalkingParallelPair`, whose objects have common successors,
and choose finite diagrams whose separate coequalizer relations identify coordinates
independently while the product diagram only generates simultaneous identifications. -/

end prodComparison.colim

end CategoryTheory.Limits

namespace AddCommGrpCat.colim

open CategoryTheory.Limits

/- Proof strategy: use the one-object groupoid of `Multiplicative (ZMod 2)`, trivial and shear
actions on finite abelian groups, and an objectwise injective map whose induced colimit map is
zero. -/

end AddCommGrpCat.colim

end
