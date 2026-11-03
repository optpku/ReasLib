/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import ReasLib.CategoryTheory.Fibered.Representable.Presentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

variable {S : Scheme.{u}}
variable {P Q : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (Over S)}
variable {U V : Over S}

variable (f : U ⟶ V) {F G : P ⟶ Q}

/- 94.4.0.1: if categories fibred in groupoids `P`, `Q` over `Over S` are
representable by schemes `U`, `V` over `S`, then `1`-morphisms `P ⟶ Q` modulo
`2`-isomorphism are identified with morphisms `U ⟶ V` in `Over S`. -/

/- Any `1`-morphism `P ⟶ Q` determines a morphism `U ⟶ V` of schemes over `S`. -/

/- Conversely, every morphism `U ⟶ V` of schemes over `S` is induced by a
`1`-morphism `P ⟶ Q`. -/

/- Two `1`-morphisms inducing the same morphism `U ⟶ V` are `2`-isomorphic. -/

/- The `2`-isomorphism between two inducing `1`-morphisms is unique. -/

