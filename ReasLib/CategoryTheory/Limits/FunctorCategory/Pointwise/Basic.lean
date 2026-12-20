/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fixed-diagram pointwise limits in functor categories

Mathlib constructs a limit or colimit of a functor-category diagram from the corresponding
pointwise (co)limits.  Its general evaluation comparison API assumes every diagram of the given
shape exists in the target category.  This file exposes the same comparison for one fixed diagram,
under exactly the pointwise instances used by Mathlib's construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w' w v v' u u'

namespace CategoryTheory.Limits.FunctorCategory

variable {J : Type w} [Category.{w'} J]
variable {K : Type u} [Category.{v} K]
variable {C : Type u'} [Category.{v'} C]

namespace evaluation

/-- Evaluation identifies the limit of a fixed functor-category diagram with the limit of its
evaluation, assuming only the pointwise limits needed for this diagram. -/
@[stacks 016Q "evaluation of a fixed pointwise limit"]
noncomputable def limitIso (F : J ⥤ K ⥤ C)
    [∀ k, HasLimit (F.flip.obj k)] (k : K) :
    (limit F).obj k ≅ limit (F ⋙ (evaluation K C).obj k) :=
  preservesLimitIso ((evaluation K C).obj k) F

/-- Evaluation identifies the colimit of a fixed functor-category diagram with the colimit of its
evaluation, assuming only the pointwise colimits needed for this diagram. -/
@[stacks 016W "evaluation of a fixed pointwise colimit"]
noncomputable def colimitIso (F : J ⥤ K ⥤ C)
    [∀ k, HasColimit (F.flip.obj k)] (k : K) :
    (colimit F).obj k ≅ colimit (F ⋙ (evaluation K C).obj k) :=
  preservesColimitIso ((evaluation K C).obj k) F

end evaluation

end CategoryTheory.Limits.FunctorCategory
