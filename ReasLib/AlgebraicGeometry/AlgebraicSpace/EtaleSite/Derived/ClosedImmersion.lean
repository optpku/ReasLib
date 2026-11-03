/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Exact
public import ReasLib.CategoryTheory.Functor.Derived.Model
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.InverseImage.Exact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.SectionsWithSupport.Adjunction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Derived.Supported
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Derived small-étale pushforward along a closed immersion of algebraic spaces

The exact functor `i_*` on abelian étale sheaves induces `etaleDerivedDirectImage` on
derived categories, which lifts to an equivalence onto `D_|Z|(X_étale)` with specified
quasi-inverse the restriction of `i⁻¹`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Functor.RightDerived

noncomputable section

universe u

-- Local instance justification (defeq pin): sheaf preadditive inference otherwise differs from the Abelian-induced structures fixed by DerivedCategory.Qh and exact-derived factorization; pin the existing canonical projections consistently for homotopy categories, additive binders, and derived models.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

variable {X Z : AlgebraicSpace S} (i : Z ⟶ X) [IsClosedImmersion i]

variable [Abelian (EtaleSheaf X)] [Abelian (EtaleSheaf Z)]

variable [HasSheafify (smallEtaleTopology X) AddCommGrpCat.{u + 1}]
variable [HasSheafify (smallEtaleTopology Z) AddCommGrpCat.{u + 1}]
variable [HasDerivedCategory (EtaleSheaf X)] [HasDerivedCategory (EtaleSheaf Z)]

end AlgebraicGeometry.AlgebraicSpace
