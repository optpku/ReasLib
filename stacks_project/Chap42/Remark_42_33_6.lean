/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.BivariantClass.Commutation

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.BivariantClass

universe u

/- Remark 42.33.6: Two bivariant classes commute when their two iterated cap actions agree
after every locally finite-type base change; equivalently, their two restricted composites
on the canonical fiber product agree. -/

