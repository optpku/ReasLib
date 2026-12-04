/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Combinatorics.Quiver.Path
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Genus
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge.Contraction
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalTail

/-!
# Imports for rational bridge contraction chains

This module re-exports quiver paths, numerical genera of proper varieties,
the rational bridge contraction interface, and the construction of the
canonical collapse of a rational tail.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

namespace RationalBridge

namespace ContractionChain

end ContractionChain

end RationalBridge

end AlgebraicGeometry
