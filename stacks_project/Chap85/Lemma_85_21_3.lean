/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.Augmented
public import ReasLib.CategoryTheory.Sites.Hypercovering.DerivedGlobalSections
import StacksCheckRecall

/-!
# Lemma 85.21.3

Let `C` be a site with fibre products and `X` an object of `C`. Let
`a : U ⟶ X` be a hypercovering of `X` in `C`. Then there is a canonical
isomorphism `RΓ(X, E) ≅ RΓ((C / U)_total, a⁻¹ E)` in `D(Ab)` for every
`E` in `D(C / X)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor ComplexShape

open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.Augmented

variable {C : Type u} [Category.{v} C]
variable [h_pb : HasPullbacks C]
include h_pb
variable (J : GrothendieckTopology C) (A : SimplicialObject.Augmented C)

variable [HasSheafify (J.over A.right) AddCommGrpCat.{max w u v}]

variable [HasGlobalSectionsFunctor (J.over A.right) AddCommGrpCat.{max w u v}]

/- Lemma 85.21.3: Let `C` be a site with fibre products and `X` an object of
`C`. Let `a : U ⟶ X` be a hypercovering of `X` in `C` as defined above. For
`E ∈ D(C / X)` the canonical map `RΓ(X, E) ⟶ RΓ((C / U)_total, a⁻¹ E)` is an
isomorphism. -/

/- The comparison `RΓ(X, -) ⟶ a⁻¹ ⋙ RΓ((C / U)_total, -)` is an isomorphism of
functors on `D(C / X)`. -/

end CategoryTheory.SimplicialObject.Augmented
