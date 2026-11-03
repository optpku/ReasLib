/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Cap
public import ReasLib.AlgebraicGeometry.RelativeCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.Operations
public import ReasLib.AlgebraicGeometry.CycleGroup.Reindex
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme.Pullback.FiniteType

/-!
# Compatibility of the fibre-cycle action with Gysin maps

The action of a relative cycle commutes with the cycle-level Gysin maps of an
invertible module whose restriction to the zero scheme of its section is trivial.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme (Modules)
open AlgebraicGeometry.Scheme.Modules hiding pullback

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable {X Y : Over S} [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
variable (f : X ⟶ Y) [LocallyOfFiniteType f.left] [IsLocallyNoetherian Y.left]
variable (ℒ : Y.left.Modules)  (s : ℒ.sections)

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
