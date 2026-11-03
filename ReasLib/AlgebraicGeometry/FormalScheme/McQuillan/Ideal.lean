/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Basic
public import ReasLib.AlgebraicGeometry.FormalScheme.McQuillan

/-!
# Weak ideals of definition on McQuillan formal schemes

An ideal sheaf on a McQuillan formal scheme is determined by its values on
formal affine opens, with the restriction-compatibility of an ideal sheaf.
It is a weak ideal of definition when those values are weak ideals of
definition of the weakly admissible section rings.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology AlgebraicGeometry
open TopologicalRing

namespace AlgebraicGeometry.McQuillan.FormalScheme

end AlgebraicGeometry.McQuillan.FormalScheme
