/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham.InverseImage
public import ReasLib.Topology.Sheaves.Ring.Definition

/-!
# Inverse image of relative de Rham complexes on topological spaces

This file is the source-facing specialization of the arbitrary-site comparison.  Its morphism is
the same explicit map built from the inverse-image unit, module sheafification, and module
pullback adjunctions.  The inverse-side API of the generic owner requires representable
flatness, which `Opens.map f` has by a mathlib instance.
-/

@[expose] public section

open CategoryTheory ComplexShape TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.DeRham.InverseImage

variable {X Y : TopCat.{u}} (f : Y ⟶ X)
variable {O₁ O₂ : X.Sheaf CommRingCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u}]
variable [(Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The morphism of inverse-image commutative ring sheaves induced by `φ`. -/
abbrev ringMap (φ : O₁ ⟶ O₂) :
    (TopCat.Sheaf.pullback CommRingCat.{u} f).obj O₁ ⟶
      (TopCat.Sheaf.pullback CommRingCat.{u} f).obj O₂ :=
  (TopCat.Sheaf.pullback CommRingCat.{u} f).map φ

end TopCat.Sheaf.DeRham.InverseImage
