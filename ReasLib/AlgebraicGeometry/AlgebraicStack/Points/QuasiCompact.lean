/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property

/-!
# Quasi-compact field-valued representatives of points

For an algebraic stack, quasi-compactness of a field-valued representative is
invariant under field extension and hence depends only on its point class.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace FieldValuedPoint

end FieldValuedPoint

namespace existsQuasiCompactFieldValuedPoint

end existsQuasiCompactFieldValuedPoint

namespace forallFieldValuedPointQuasiCompact

end forallFieldValuedPointQuasiCompact

end AlgebraicGeometry.AlgebraicStack
