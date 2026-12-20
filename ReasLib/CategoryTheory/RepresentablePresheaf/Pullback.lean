/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullbacks of set-valued presheaves

Pullbacks of presheaves are computed objectwise.  The comparison below identifies an evaluated
presheaf pullback with the explicit type of pairs satisfying the pullback equation.
-/

@[expose] public section

universe w v u

open CategoryTheory

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]
variable {F G H : Cᵒᵖ ⥤ Type w}

/-- Evaluation of a pullback of set-valued presheaves is canonically isomorphic to the explicit
type-level pullback. -/
@[stacks 0022 "objectwise explicit fibre product of presheaves"]
noncomputable def presheafPullbackObjIso
    (a : F ⟶ G) (b : H ⟶ G) (X : C) :
    (pullback a b).obj (Opposite.op X) ≅
      Types.PullbackObj (a.app (Opposite.op X)) (b.app (Opposite.op X)) :=
  pullbackObjIso a b (Opposite.op X) ≪≫
    Types.pullbackIsoPullback (a.app (Opposite.op X)) (b.app (Opposite.op X))

end CategoryTheory.Limits
