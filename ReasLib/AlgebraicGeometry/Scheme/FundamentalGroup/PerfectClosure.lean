/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.PurelyInseparable
public import ReasLib.FieldTheory.PurelyInseparable.PerfectClosure
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.UniversalHomeomorphism

/-!
# Perfect closures and the étale fundamental group

This module brings together perfect closures of fields, purely inseparable
base extensions of schemes over a field, and the étale fundamental group
and universal homeomorphism APIs. It includes the notation for the perfect
closure inside a chosen algebraic closure.
-/

@[expose] public section

open CategoryTheory
open scoped PerfectClosure

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
