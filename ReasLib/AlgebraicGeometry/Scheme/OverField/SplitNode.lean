/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Nodal
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Conormal

/-!
# Local algebra for split nodes

This module re-exports the nodal-scheme setup, finite-type schemes over a field,
and Krull dimension. It also exposes the canonical map from the symmetric
algebra of an ideal's conormal module to the associated graded ring of the
ideal, a tool for studying the graded local algebra at a node.
-/

@[expose] public section

open IsLocalRing
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
