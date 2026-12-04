/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary

/-!
# Pushforward of algebraic cycles

This module re-exports Mathlib's pushforward of algebraic cycles along
quasicompact morphisms. The pushforward weights contributions by residue
field degrees at points where the specified source and target weights agree.
The other imports cover proper morphisms, universal catenarity, and relative
dimension functions formed using residue field transcendence degrees.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.AlgebraicCycle

end AlgebraicGeometry.AlgebraicCycle
