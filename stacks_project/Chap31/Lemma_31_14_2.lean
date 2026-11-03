/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Normal
import StacksCheckRecall

open CategoryTheory

noncomputable section

universe u

variable {S : AlgebraicGeometry.Scheme.{u}} (D : S.IdealSheafData)

/- Lemma 31.14.2 (1): the conormal sheaf of an effective Cartier divisor is the pullback of
its ideal sheaf `D.negSheaf`. -/

/- Lemma 31.14.2 (2): the normal sheaf of an effective Cartier divisor is the pullback of
its associated sheaf `D.associatedSheaf`. -/

