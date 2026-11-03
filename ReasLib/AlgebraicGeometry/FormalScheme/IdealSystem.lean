/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalScheme.Ideal
public import Mathlib.Order.Directed
public import Mathlib.Topology.QuasiSeparated

/-!
# Fundamental systems of ideals of definition

A fundamental system of ideals of definition on an EGA formal scheme is a
family of ideals of definition which, on every formal affine open, is a
neighbourhood basis of `0`.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology AlgebraicGeometry
open TopologicalRing

namespace AlgebraicGeometry.FormalScheme

open TopologicalRing.Ideal

end AlgebraicGeometry.FormalScheme
