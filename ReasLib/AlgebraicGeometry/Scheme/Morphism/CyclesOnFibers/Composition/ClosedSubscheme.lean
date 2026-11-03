/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Composition
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily.ClosedSubscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Associated closed-subscheme cycle families under composition

Composition of associated fibre-cycle families of closed subschemes recovers the
associated family of the scheme-theoretic fibre product when the first closed
subscheme is flat over the intermediate scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
