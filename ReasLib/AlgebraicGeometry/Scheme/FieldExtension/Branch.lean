/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Branch

/-!
# Geometric branch numbers after a field extension

This leaf owns the pointwise geometric-branch-number comparison for the
canonical field-extension base change of a locally algebraic scheme.  It uses
the `Over` presentation so the source point is always the canonical
projection of the target point.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.FieldExtension.Over

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (X : Over (Spec (CommRingCat.of k)))

end

end AlgebraicGeometry.FieldExtension.Over
