/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.CatCommSq
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.TwoMorphism.Square
public import ReasLib.CategoryTheory.Sites.BeckChevalley
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.RingedMorphism

/-!
# Functoriality squares of lisse-étale and flat-fppf ringed topoi

A smooth (resp. flat) morphism of algebraic stacks fills a commutative square of
ringed topoi whose horizontal edges are the restricted-site inclusions and
whose vertical edges are the restricted and associated morphisms. The mixed
identities `f'_*(g')⁻¹ ≅ g⁻¹ f_*` and `g'_!(f')⁻¹ ≅ f⁻¹ g_!` are the
Beck-Chevalley isomorphism of that square and its left-adjoint mate.
The explicit existence hypotheses express the bounded-site size convention.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.Functor
open FiberedCategoryOver.Groupoids
open RingedSite.ToposHom
open scoped Bicategory MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
