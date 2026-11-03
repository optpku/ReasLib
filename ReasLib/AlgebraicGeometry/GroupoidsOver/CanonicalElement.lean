/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.KaehlerSquareZero
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation

/-!
# Canonical infinitesimal deformation along Kähler differentials

Pulling back a fibre object `x` over `Spec(A)` along the section
`a ↦ (a, d_{A/Λ}(a))` of `A[Ω_{A/Λ}]` produces the canonical lift
in `T_x(Ω_{A/Λ}) = Lift(x, A[Ω_{A/Λ}])`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}
variable {Λ A : CommRingCat.{u}} (v : Λ ⟶ A)
variable {σΛ : Spec Λ ⟶ S} {σA : Spec A ⟶ S} (hv : Spec.map v ≫ σΛ = σA)
variable (x : X.p.Fiber (Over.mk σA))

end AlgebraicGeometry.GroupoidsOver
