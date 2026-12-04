/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Presheaf.Fiber
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Presheaves over a base and the topology of algebraic-space points

This module re-exports presheaf constructions on schemes over a base, including restriction of
sections along morphisms of schemes. It also re-exports the canonical topology on algebraic-space
points, where openness is tested by pullback along representable étale morphisms from schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty TopologicalSpace TypeCat
open AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.Scheme.Over

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
