/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Section
import StacksCheckRecall

/-!
# Sections of morphisms of algebraic stacks

A 2-section of a morphism of algebraic stacks is representable by algebraic
spaces and locally of finite type. It is unramified if the morphism is DM,
locally quasi-finite if the morphism is quasi-DM, proper if the morphism is
separated, and quasi-compact and quasi-separated if the morphism is
quasi-separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 101.4.9 (1): let `f : X ⟶ T` be a morphism of algebraic stacks. Let
`s : T ⟶ X` be a morphism such that `s ≫ f` is 2-isomorphic to `𝟙 T`. Then
`s` is representable by algebraic spaces and locally of finite type. -/

/- A 2-section of a morphism of algebraic stacks is representable by algebraic
spaces. -/

/- Lemma 101.4.9 (2): let `f : X ⟶ T` be a morphism of algebraic stacks. Let
`s : T ⟶ X` be a morphism such that `s ≫ f` is 2-isomorphic to `𝟙 T`. If `f`
is DM, then `s` is unramified. -/

/- Lemma 101.4.9 (3): let `f : X ⟶ T` be a morphism of algebraic stacks. Let
`s : T ⟶ X` be a morphism such that `s ≫ f` is 2-isomorphic to `𝟙 T`. If `f`
is quasi-DM, then `s` is locally quasi-finite. -/

/- Lemma 101.4.9 (4): let `f : X ⟶ T` be a morphism of algebraic stacks. Let
`s : T ⟶ X` be a morphism such that `s ≫ f` is 2-isomorphic to `𝟙 T`. If `f`
is separated, then `s` is proper. -/

/- Lemma 101.4.9 (5): let `f : X ⟶ T` be a morphism of algebraic stacks. Let
`s : T ⟶ X` be a morphism such that `s ≫ f` is 2-isomorphic to `𝟙 T`. If `f`
is quasi-separated, then `s` is quasi-compact and quasi-separated. -/

/- A 2-section of a quasi-separated morphism of algebraic stacks is
quasi-compact. -/

/- A 2-section of a quasi-separated morphism of algebraic stacks is
quasi-separated. -/

end AlgebraicGeometry.AlgebraicStack
