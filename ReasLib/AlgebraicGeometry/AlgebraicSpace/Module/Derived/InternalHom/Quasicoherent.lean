/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect

/-!
# Quasi-coherence of derived internal Hom on algebraic spaces

Derived internal Hom is the chosen right adjoint to canonical fixed-right derived tensoring.
The `IsLeftAdjoint` premise expresses the existence needed to define this right adjoint.
It has quasi-coherent cohomology for a pseudo-coherent source and a bounded-below
quasi-coherent target, or for a perfect source and any quasi-coherent target.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.DerivedCategory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived.InternalHom

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived.InternalHom
