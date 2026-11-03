/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Object
public import ReasLib.AlgebraicGeometry.AlgebraicStack.BaseChange

/-!
# Change of base scheme for relative separation axioms

The properties of being quasi-DM, quasi-separated, or separated over a scheme
are stable under change of base scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsQuasiDMOver

end IsQuasiDMOver

namespace IsQuasiSeparatedOver

end IsQuasiSeparatedOver

namespace IsSeparatedOver

end IsSeparatedOver

end AlgebraicGeometry.AlgebraicStack
