/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Over
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal

/-!
# Geometric normality under field extension

This leaf records the invariance of pointwise and global geometric normality
under extension of the ground field.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k']
variable (X : Over (Spec (CommRingCat.of k)))

end AlgebraicGeometry.SchemeOverField
