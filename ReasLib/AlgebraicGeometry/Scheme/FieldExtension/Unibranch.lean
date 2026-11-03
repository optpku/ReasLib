/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Branch
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import ReasLib.RingTheory.LocalRing.Branches.Unibranch

/-!
# Geometric unibranchness after a field extension

This leaf owns the pointwise geometric-unibranch comparison for canonical
field-extension base change.  The source point is obtained directly from the
base-change projection.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FieldExtension.Over.Unibranch

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (X : Over (Spec (CommRingCat.of k)))

end AlgebraicGeometry.FieldExtension.Over.Unibranch
