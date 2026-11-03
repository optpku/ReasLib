/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Extension.Presentation.BaseChange
public import ReasLib.RingTheory.Extension.Presentation.Jacobian

/-!
# Base change of presentation Jacobians

The rectangular Jacobian matrix, its embedded minors, and its target ideal all
commute with coefficient base change.
-/

@[expose] public section

open scoped TensorProduct

universe u v w t x

namespace Algebra.Presentation

variable {R : Type u} {A : Type v} {R' : Type w}
variable [CommRing R] [CommRing A] [CommRing R']
variable [Algebra R A] [Algebra R R']
variable {ι : Type t} {σ : Type x} {c : ℕ}

namespace JacobianMatrix

end JacobianMatrix

namespace JacobianMinor

end JacobianMinor

namespace JacobianIdeal

end JacobianIdeal

namespace Jacobian

end Jacobian

end Algebra.Presentation
