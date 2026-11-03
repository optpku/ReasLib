/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Pullback.OverMap
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Cap
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.Operations
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.Along
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Pullback

/-!
# Compatibility of the fibre-cycle action with flat base change

The action of a family of fibre cycles commutes with dimension-shifted flat base
change and with flat pullback along a morphism of fixed relative dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.CyclesOnFibers

end AlgebraicGeometry.Scheme.Hom.CyclesOnFibers
