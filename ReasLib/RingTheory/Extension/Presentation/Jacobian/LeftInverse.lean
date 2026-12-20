/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.LeftInverse
public import ReasLib.RingTheory.Extension.Presentation.Jacobian

/-!
# Scalar left inverses for presentation Jacobians

This leaf specializes the determinantal-ideal left-inverse API to an arbitrary
finite family of relation rows in a presentation Jacobian.  It has no
standard-smooth or standard-element hypotheses.
-/

@[expose] public section

open scoped Matrix

universe u v w t

namespace Algebra.Presentation.Jacobian

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {ι : Type w} {σ : Type t} [Fintype ι]
variable {c : ℕ}

/-- The selected relation rows of the Jacobian matrix, evaluated in the target
algebra. -/
@[stacks 07ET]
noncomputable def rows
    (P : Presentation R A ι σ) (r : Fin c ↪ σ) : Matrix (Fin c) ι A :=
  fun j i ↦ target P (r j) i

end Algebra.Presentation.Jacobian
