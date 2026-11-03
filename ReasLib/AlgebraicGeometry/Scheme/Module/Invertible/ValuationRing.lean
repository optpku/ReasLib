/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Valuation.ValuationRing
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Invertible modules over valuation rings

This module studies triviality of invertible modules in families of schemes over valuation rings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory RingedSpace Scheme.Hom Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace Invertible

end Invertible
end Modules
end Scheme
end AlgebraicGeometry
