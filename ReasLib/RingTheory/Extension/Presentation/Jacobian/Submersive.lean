/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import ReasLib.RingTheory.Extension.Presentation.Jacobian

/-!
# Jacobians of pre-submersive presentations

This leaf identifies mathlib's square Jacobian matrix of a pre-submersive
presentation with the corresponding row-and-column restriction of the generic
rectangular presentation Jacobian.
-/

@[expose] public section

open scoped Matrix

universe u v w t

namespace Algebra.PreSubmersivePresentation.Jacobian

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {ι : Type w} {σ : Type t}

end Algebra.PreSubmersivePresentation.Jacobian
