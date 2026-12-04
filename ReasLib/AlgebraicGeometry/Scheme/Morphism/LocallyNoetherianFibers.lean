/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Noetherian.Fppf

/-!
# Morphisms with locally Noetherian fibres

The morphism property `LocallyNoetherianFibers` requires the scheme-theoretic
fibre over each point of the target to be locally Noetherian. Each fibre is
taken over the spectrum of the residue field at that point.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- The property of a scheme morphism whose fibres are locally Noetherian. -/
def LocallyNoetherianFibers : MorphismProperty Scheme.{u} :=
  fun _ Y f ↦ ∀ y : Y, IsLocallyNoetherian (f.fiber y)

namespace LocallyNoetherianFibers

end LocallyNoetherianFibers

end AlgebraicGeometry
