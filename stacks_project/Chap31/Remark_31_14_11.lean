/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Exact
import StacksCheckRecall

open CategoryTheory

noncomputable section

universe u

variable {X : AlgebraicGeometry.Scheme.{u}}
variable (ℒ : X.Modules) 
variable (s : ℒ.sections) [AlgebraicGeometry.RingedSpace.IsRegularSection ℒ s]
variable (D : X.IdealSheafData)

/- Remark 31.14.11: a regular section of an invertible module sheaf cuts out an effective
Cartier divisor. -/

/- The section map and restriction to the zero scheme form a short exact complex. -/

/- The dual-section map and the structure sheaf of the zero scheme form a short exact
complex. -/

/- The canonical section of an effective Cartier divisor and restriction to its normal sheaf
form a short exact complex. -/

/- The ideal sheaf of an effective Cartier divisor and its structure-sheaf quotient form a
short exact complex. -/

