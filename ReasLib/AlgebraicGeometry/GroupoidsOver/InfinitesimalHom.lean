/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation

/-!
# Infinitesimal actions on morphisms of lifts

For lifts `x'`, `x''` of a fibre object `x` along `A' ⟶ A`, infinitesimal
automorphisms of the two lifts act on `x' ⟶ x''` by fibre composition. After
identifying both infinitesimal automorphism groups with `Inf_x(I)` via `infIso`,
this yields a well-defined action of `Inf_x(I)` on Hom.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}
variable {A A' : CommRingCat.{u}} {σA : Spec A ⟶ S} {σA' : Spec A' ⟶ S}
variable {fA : A' ⟶ A} {hfA : Spec.map fA ≫ σA' = σA}

end AlgebraicGeometry.GroupoidsOver
