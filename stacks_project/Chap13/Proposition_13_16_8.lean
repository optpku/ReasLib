/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Canonical
import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
import StacksCheckRecall

@[expose] public section

/-!
# Proposition 13.16.8 (05TA)

The proposition is a source-facing view of the reusable bounded acyclic-class API. The canonical
object properties are `Functor.RightAcyclic.Bounded` and `Functor.LeftAcyclic.Bounded`; the chapter
does not re-own their replacement or cone arguments.
-/

open CategoryTheory
open CategoryTheory.Functor

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive]

section Right

variable [(Functor.RightAcyclic.Bounded F).HasMonoEmbedding]

/- Proposition 13.16.8 (05TA) (1): enough bounded-below right-acyclic objects make the
bounded-below right-derived functor source-defined everywhere. -/

/- Proposition 13.16.8 (05TA) (2): the resulting total right-derived functor is exact, expressed
by the canonical triangulated-functor owner. -/

/- Proposition 13.16.8 (05TA) (3): every termwise bounded-below right-acyclic complex computes
the bounded-below right-derived functor. -/

end Right

section Left

/- Proposition 13.16.8 (05TA) (4): enough bounded-above left-acyclic objects make the
bounded-above left-derived functor source-defined everywhere. -/

/- Proposition 13.16.8 (05TA) (5): the resulting total left-derived functor is exact, expressed
by the canonical triangulated-functor owner. -/

/- Proposition 13.16.8 (05TA) (6): every termwise bounded-above left-acyclic complex computes
the bounded-above left-derived functor. -/

end Left

end CategoryTheory
