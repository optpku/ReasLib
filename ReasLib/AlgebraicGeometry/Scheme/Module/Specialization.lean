/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberAssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiberSupportDimension
public import ReasLib.Algebra.Module.Flat.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization

/-!
# Scheme modules and specialization over a discrete valuation ring

This module brings together the associated-cycle imports, the Krull dimension of the support
of a module pulled back to a scheme-theoretic fiber, and flatness after restriction of scalars.
It also re-exports generic and special fibers and the construction that takes the
scheme-theoretic image of a generic-fiber point closure and pulls it back to the special fiber.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {X : Scheme.{u}} [IsLocallyNoetherian X]
variable (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
variable (F : X.Modules) [F.IsCoherent] (r : ℕ)

end AlgebraicGeometry.Scheme.Modules
