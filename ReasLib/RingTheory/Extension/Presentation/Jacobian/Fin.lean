/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Data.Set.PowersetCard.Fin
public import ReasLib.RingTheory.Extension.Presentation.Jacobian

/-!
# Finite-coordinate views of presentation Jacobians

This leaf relates embedding-indexed Jacobian minors to the ordered-subset and
initial-coordinate notation used by finite presentations.
-/

@[expose] public section

universe u v t

namespace Algebra.Presentation

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable {σ : Type t} {n m c : ℕ}

/-- The Jacobian minor selected by an arbitrary relation embedding and a
canonically ordered `c`-element subset of `Fin n`. -/
@[stacks 07ER]
noncomputable def jacobianColumnMinor
    (P : Presentation R A (Fin n) σ) (rows : Fin c ↪ σ)
    (I : Set.powersetCard (Fin n) c) : P.Ring :=
  P.jacobianMinor (I.1.orderEmbOfFin I.2).toEmbedding rows

/-- The leading Jacobian determinant selected by the first `c` variables and
the first `c` relations. -/
@[stacks 07C8]
noncomputable def leadingJacobianDet
    (P : Presentation R A (Fin n) (Fin m))
    (hcₙ : c ≤ n) (hcₘ : c ≤ m) : P.Ring :=
  P.jacobianMinor (Fin.castLEEmb hcₙ) (Fin.castLEEmb hcₘ)

namespace JacobianIdeal

end JacobianIdeal

end Algebra.Presentation
