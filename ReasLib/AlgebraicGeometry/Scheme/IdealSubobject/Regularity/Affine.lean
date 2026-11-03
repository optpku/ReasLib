/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Regularity

/-!
# Affine criteria for regular ideal subobjects

Regularity conditions on an ideal subobject of a scheme can be detected on affine
neighborhoods of the support of its quotient.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IdealSubobject

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.IdealSubobject
