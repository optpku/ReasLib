/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Extension.Presentation.Basic

/-!
# Base change of algebra presentations

This leaf records the kernel and evaluation interfaces of presentation base
change independently of any selected relation or Jacobian data.
-/

@[expose] public section

open scoped TensorProduct

universe u v w t x

namespace Algebra.Presentation.BaseChange

variable {R : Type u} {A : Type v} {R' : Type w}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']
variable {ι : Type t} {σ : Type x}

end Algebra.Presentation.BaseChange
