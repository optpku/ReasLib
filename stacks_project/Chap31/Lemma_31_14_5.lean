/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback.AssociatedSheaf
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

variable {S S' : AlgebraicGeometry.Scheme.{u}}
variable (D : S.IdealSheafData) (f : S' ⟶ S)

/- Lemma 31.14.5 (1): the pullback of the sheaf associated to an effective Cartier divisor is
canonically isomorphic to the sheaf associated to the pullback divisor. -/

/- Lemma 31.14.5 (2): the canonical pullback isomorphism carries the pullback of the canonical
section to the canonical section of the pullback divisor. -/

