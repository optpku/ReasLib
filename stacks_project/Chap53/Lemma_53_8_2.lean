/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Curve
public import ReasLib.AlgebraicGeometry.Scheme.OverField

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable (X : SchemeOverField k) [IsProper X.hom]

#check (inferInstance : IsProper (FieldExtension.toBase k K X.hom))

/- Lemma 53.8.2: after extending the ground field from `k` to `K`, a proper
one-dimensional scheme with ground-field global functions retains these properties and its genus. -/

end AlgebraicGeometry.SchemeOverField
