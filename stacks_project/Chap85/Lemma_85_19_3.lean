/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Hypercovering.DerivedGlobalSections

/-!
# Lemma 85.19.3

Let `C` be a site with fibre products and `X` an object of `C`. Let `K` be a
hypercovering of `X`. Then there is a canonical isomorphism
`RΓ(X, E) ≅ RΓ((C / K)_total, a⁻¹ E)` in `D(Ab)` for every `E` in `D(C / X)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Functor ComplexShape

open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering

variable {C : Type u} [Category.{v} C]
variable [h_pb : HasPullbacks C]
include h_pb
variable (J : GrothendieckTopology C) (X : C) 
variable [HasSheafify (J.over X) AddCommGrpCat.{max w u v}]

variable [HasGlobalSectionsFunctor (J.over X) AddCommGrpCat.{max w u v}]

/- Lemma 85.19.3: Let `C` be a site with fibre products and `X` an object of
`C`. Let `K` be a hypercovering of `X`. For `E ∈ D(C / X)` the canonical map
`RΓ(X, E) ⟶ RΓ((C / K)_total, a⁻¹ E)` is an isomorphism. -/

/- The comparison `RΓ(X, -) ⟶ a⁻¹ ⋙ RΓ((C / K)_total, -)` is an isomorphism of
functors. -/

end CategoryTheory.Hypercovering
