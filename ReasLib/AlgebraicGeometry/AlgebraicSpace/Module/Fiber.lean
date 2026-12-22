/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.Topology.Sheaves.Stalks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Fiber.Point
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SchemeComparison.Pushforward
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Bilinear
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Inverse
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample

/-! # Restriction to fibres and the canonical stalk-to-fibre map -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `higherDirectImage`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {Y : Scheme.{u}} {X : AlgebraicSpace Y}

/-- The morphism of algebraic spaces from a representing scheme of the fibre into `X`. -/
def fiberSchemeι (f : X ⟶ ofOver (Over.mk (𝟙 Y))) (y : Y) {T : Over Y}
    (e : fiber f y ≅ ofOver T) : ofOver T ⟶ X :=
  e.inv ≫ fiberι f y

/-- `fiberSchemeι f y e` is `e.inv ≫ fiberι f y`. -/
theorem fiberSchemeι_eq (f : X ⟶ ofOver (Over.mk (𝟙 Y))) (y : Y) {T : Over Y}
    (e : fiber f y ≅ ofOver T) :
    fiberSchemeι f y e = e.inv ≫ fiberι f y :=
  rfl

/-- Pushforward of scheme modules evaluates on an open by preimage. -/
theorem pushforward_moduleSectionsOnOpen {Z : Scheme.{u}} (g : Z ⟶ Y) (M : Z.Modules)
    (U : Y.Opens) :
    RingedSpace.moduleSectionsOnOpen ((Scheme.Modules.pushforward g).obj M) U =
      RingedSpace.moduleSectionsOnOpen M (g ⁻¹ᵁ U) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Modules
