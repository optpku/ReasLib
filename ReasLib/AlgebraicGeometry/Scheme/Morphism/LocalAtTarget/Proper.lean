/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.UniversallyClosed
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.Separated
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalAtTarget.FiniteType

/-!
# Proper morphisms and locality on the target

This module re-exports the theory of proper morphisms, including Zariski
locality on the target. Properness combines separatedness, universal
closedness and local finite type. The accompanying ReasLib imports
collect target-local material for separatedness, universal closedness
and finite type.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.IsProper

end AlgebraicGeometry.IsProper
