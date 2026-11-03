/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import ReasLib.AlgebraicGeometry.GroupoidsOver.HigherDirectImage
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Cohomology.FibreProduct
public import ReasLib.CategoryTheory.Sites.GlobalSections.RightDerived
public import ReasLib.CategoryTheory.Abelian.Injective.Resolution.ExactMap

/-!
# Injective-resolution comparison for higher direct images

`R^i f_* F` is computed from `f_*` of an injective resolution. Objectwise homology
of that complex at `y` is `H^i_τ` of `pr⁻¹ F` on the Yoneda 2-fibre product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open FiberedCategoryOver.Groupoids Functor HomologicalComplex Opposite ComplexShape
open CochainComplex.HomComplex
open scoped Bicategory

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `Functor.rightDerived` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `isoRightDerivedObj` and Additive instances on `toSheaf`/module pushforward.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X Y : GroupoidsOver S} (f : X ⟶ Y) (τ : StandardTopology)
variable [HasSheafify (X.associatedTopology τ) AddCommGrpCat.{u + 1}]
variable [HasSheafify (Y.associatedTopology τ) AddCommGrpCat.{u + 1}]
variable [HasInjectiveResolutions
    (Sheaf (X.associatedTopology τ) AddCommGrpCat.{u + 1})]

variable [HasWeakSheafify (X.associatedTopology τ) AddCommGrpCat.{u + 1}]

end AlgebraicGeometry.GroupoidsOver
