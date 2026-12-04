/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Differentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FormallyEtale
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder.FormallyUnramified

/-!
# Formal étaleness and universal first-order thickenings

This module re-exports formal étaleness and its unique lifting criterion, together with
the universal first-order thickening framework for formal unramifiedness. It also
re-exports conormal modules and relative differentials.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.FormallyEtale

end AlgebraicGeometry.FormallyEtale
