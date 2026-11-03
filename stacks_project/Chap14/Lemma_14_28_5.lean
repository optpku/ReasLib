/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.Cech.Conerve.SplitMono.Homotopy
import StacksCheckRecall

/-!
@stack 019Z
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {X Y : C} {f : X ⟶ Y}
variable [HasPushouts C]
variable (r : SplitMono f)

/- Companion formula for Lemma 14.28.5 (019Z): on every coproduct factor, the retraction-induced
endomorphism is given by the idempotent `r.retraction ≫ f`. -/

/- Lemma 14.28.5 (019Z) (1): the endomorphism of the Čech conerve induced by the retraction of
a split monomorphism is product-free `Δ[1]`-homotopic to the identity. -/

/- Lemma 14.28.5 (019Z) (2): the Čech conerve of a split monomorphism is homotopy equivalent
to the constant cosimplicial object on its source. -/

/- The canonical relation-level API and its explicit `Δ[1]` presentation name. -/
#check HomRel.Equiv.toIso

#check CosimplicialObject.homotopyRel

end CategoryTheory
