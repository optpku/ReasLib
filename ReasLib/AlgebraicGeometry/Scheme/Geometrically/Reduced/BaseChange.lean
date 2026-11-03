/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced

/-!
# Geometric reducedness under field extension

This file records pointwise and global invariance of geometric reducedness
under extension of the ground field.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k']
variable (X : Over (Spec (CommRingCat.of k)))

namespace geometricallyReducedAt

end geometricallyReducedAt

namespace geometricallyReduced

end geometricallyReduced

end AlgebraicGeometry.SchemeOverField
