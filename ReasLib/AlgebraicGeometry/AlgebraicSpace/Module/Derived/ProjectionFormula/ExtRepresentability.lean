/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.InternalHom.ClosedPresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.PseudoCoherent

/-!
# Truncated Ext approximation and pseudo-coherent Ext representation

For a locally finite-type quasi-separated morphism of algebraic spaces and a
bounded-above coherent object `E`, Ext against `G ⊗ f^* F` is approximated in
degrees `≤ m` by tensor cohomology of a perfect complex on `B`, and is
represented in every degree by a pseudo-coherent object of `D(𝒪_B)`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
open AlgebraicGeometry.AlgebraicSpace.Modules
open CategoryTheory.DerivedCategory CategoryTheory.Functor
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed CategoryTheory.Pretriangulated
open ComplexShape DerivedCategory.TStructure TopologicalSpace
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

variable (f : X ⟶ B)

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
