/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Triangulated
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.CategoryTheory.Pretriangulated.Homological.ShiftVanishing
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Perfect complexes and cohomological boundedness

This module gathers the triangulated closure properties of perfect complexes
with coherent sheaves on locally noetherian schemes and smooth and proper
morphisms. It re-exports criteria for the values of a homological functor to
vanish on shifts outside a bounded range.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v w

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
