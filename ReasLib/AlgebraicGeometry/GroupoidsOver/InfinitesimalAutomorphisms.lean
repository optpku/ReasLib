/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Cartesian

/-!
# Infinitesimal automorphisms of a fibered lift

For a lift `x'` of a fibre object `x` along an `S`-algebra map `A' ⟶ A`, the group
`Inf(x'/x)` is the equalizer subgroup of fibre automorphisms of the codomain of `x'`
that fix the underlying total morphism of the lift. This coincides with the kernel of
restriction `Aut(x') →* Aut(x)` along the cartesian universal property of the lift.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}
variable {A A' : CommRingCat.{u}} {σA : Spec A ⟶ S} {σA' : Spec A' ⟶ S}
variable {x : X.p.Fiber (Over.mk σA)} {fA : A' ⟶ A}
variable {hfA : Spec.map fA ≫ σA' = σA}

end AlgebraicGeometry.GroupoidsOver
