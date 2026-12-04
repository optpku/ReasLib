/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.PoincareDuality.Hodge
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.Cohomology.Differential

/-!
# Top Hodge differential and Poincaré duality

This module combines the Hodge duality setting for smooth proper schemes
over a field with the Gysin and Hodge cup product interfaces. It also exports
the cohomology comparison for direct image along a closed embedding. These
imports provide the setting for studying the de Rham differential into the
top exterior degree.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

end AlgebraicGeometry.Scheme.DeRham
