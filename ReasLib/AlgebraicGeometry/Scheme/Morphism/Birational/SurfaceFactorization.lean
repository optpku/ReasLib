/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.FinitePointSequence

/-!
# Birational morphisms and point blowups of surfaces

This module re-exports the theory of birational morphisms, including their
description through generic points and stalks, together with proper morphisms,
regular schemes, and Krull dimension. It also re-exports the ingredients for
forming sequences of blowups at points.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
