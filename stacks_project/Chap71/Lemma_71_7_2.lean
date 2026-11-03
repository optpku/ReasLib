/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier.Conormal
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

variable {S : Scheme.{u}} {D X : AlgebraicSpace S}
variable (i : D ⟶ X) 

/- Lemma 71.7.2. The conormal sheaf of an effective Cartier divisor is the
restriction of its ideal sheaf, equivalently its negative divisor sheaf. -/

