/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.QuotientStack.AbstractGroup
public import ReasLib.AlgebraicGeometry.QuotientStack.ConstantGroup

/-!
# Quotients by abstract group actions

The common universe of the group and the base scheme supplies the size restriction
needed to represent the constant sheaf by the coproduct group scheme.
-/

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Remark 95.15.5. The abstract-group quotient is equivalent over the fppf base
to the quotient by its induced constant-group-scheme action. -/

