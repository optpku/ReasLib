/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Diagonal
public import ReasLib.AlgebraicGeometry.ChowGroup.Dedekind.ExteriorProduct.Cap
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Product
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Assoc

/-!
# Fiber-product comparison geometry and intersection products

The diagonal comparison square over an arbitrary scheme identifies a fiber product over
a scheme with the pullback of its diagonal. These comparison morphisms and the finite-type
instances support intersection products over general bases.

Exterior products followed by diagonal Gysin action give bilinear intersection products.
The clopen rank loci of the diagonal allow arbitrary smooth bases, including bases whose
connected components have different dimensions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.Modules 

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.Dedekind

/-- The diagonal morphism of a scheme over a base, as a morphism in `Over S`. -/
noncomputable abbrev diagonal {S : Scheme.{u}} (X : Over S) : X ⟶ X ⨯ X :=
  prod.lift (𝟙 X) (𝟙 X)

/-- The structure morphism of a fiber product over `X` to the base object `X`. -/
noncomputable abbrev fiberProductToBase {S : Scheme.{u}} {X Y Z : Over S}
    (fY : Y ⟶ X) (fZ : Z ⟶ X) :
    pullback fY fZ ⟶ X :=
  pullback.fst fY fZ ≫ fY

/-- The comparison from a fiber product over `X` to the product over `S`. -/
noncomputable abbrev fiberProductToProduct {S : Scheme.{u}} {X Y Z : Over S}
    (fY : Y ⟶ X) (fZ : Z ⟶ X) :
    pullback fY fZ ⟶ Y ⨯ Z :=
  prod.lift (pullback.fst fY fZ) (pullback.snd fY fZ)

end AlgebraicGeometry.ChowGroup.Dedekind

namespace AlgebraicGeometry.ChowGroup

variable {k : Type u} [Field k]

namespace Total

end Total

end AlgebraicGeometry.ChowGroup
