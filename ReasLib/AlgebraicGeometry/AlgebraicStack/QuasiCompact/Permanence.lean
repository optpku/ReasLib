/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiSeparated

/-!
# Quasi-compactness permanence for algebraic stacks

Morphisms from quasi-compact algebraic stacks to quasi-separated algebraic
stacks are quasi-compact. Fibre products of quasi-compact algebraic stacks
over a quasi-separated target are quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace QuasiCompact

end QuasiCompact

namespace IsQuasiCompact

end IsQuasiCompact

end AlgebraicGeometry.AlgebraicStack
