/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.Tactic.CrossRefAttribute

/-!
# Continuity for precoverage-presented sites

The bundled condition here is the source-facing version of continuity for sites given by
precoverages.  It records preservation of covers and of the pullbacks that occur in them.
-/

@[expose] public section

open CategoryTheory Limits

universe uC uD vC vD

namespace CategoryTheory.Functor.Precoverage

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- A functor between precoverage-presented sites preserves covering families and their induced
pullbacks. -/
@[stacks 00WV "continuous functor of precoverages"]
class IsContinuous
    (u : C ⥤ D) (J : _root_.CategoryTheory.Precoverage C)
    (K : _root_.CategoryTheory.Precoverage D) : Prop where
  /-- Covering families are preserved by the precoverage comap. -/
  toLeComap : J ≤ K.comap u
  /-- Pullbacks along members of a covering family are preserved. -/
  preservesPullback
    {V : C} {R : Presieve V} (hR : R ∈ J V) {Y : C} {i : Y ⟶ V} (hi : R i)
    {T : C} (f : T ⟶ V) [HasPullback f i] :
    PreservesLimit (cospan f i) u

namespace IsContinuous

variable {J : _root_.CategoryTheory.Precoverage C}
variable {K : _root_.CategoryTheory.Precoverage D} {u : C ⥤ D}

end IsContinuous

end CategoryTheory.Functor.Precoverage
