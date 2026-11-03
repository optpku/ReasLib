/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.ClosedSubscheme
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Cap

/-!
# Closed-subscheme fibre-cycle actions

The fibre-cycle family of a closed subscheme flat over the base acts on a
closed-subscheme cycle by taking the associated cycle of the scheme-theoretic
fibre product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
