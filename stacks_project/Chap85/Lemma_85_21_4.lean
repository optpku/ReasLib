/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Hypercovering.Augmented
public import ReasLib.CategoryTheory.Sites.Hypercovering.CartesianDerivedEquivalence

/-!
# Lemma 85.21.4

Let `C` be a site with fibre products and `X` an object of `C`. Let
`a : U ⟶ X` be a hypercovering of `X` in `C`. Let `A` denote the weak Serre
subcategory of cartesian abelian sheaves on `(C / U)_total`. Then `a⁻¹`
defines an equivalence `D⁺(C / X) ≌ D_A⁺((C / U)_total)` with quasi-inverse
`Ra_*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty
open Functor

open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.Augmented

variable {C : Type u} [Category.{v} C]
variable [h_pb : HasPullbacks C]
include h_pb
variable (J : GrothendieckTopology C) (A : SimplicialObject.Augmented C)

variable [HasSheafify (J.over A.right) AddCommGrpCat.{max w u v}]

/- Lemma 85.21.4: Let `C` be a site with fibre products and `X` an object of
`C`. Let `a : U ⟶ X` be a hypercovering of `X` in `C` as defined above. Let `A`
denote the weak Serre subcategory of cartesian abelian sheaves on
`(C / U)_total`. Then `a⁻¹` defines an equivalence
`D⁺(C / X) ≌ D_A⁺((C / U)_total)` with quasi-inverse `Ra_*`. -/

/- Cartesian abelian sheaves on the total site form a weak Serre subcategory. -/

/- The forward functor is the canonical corestricted inverse image `a⁻¹`. -/

/- The inverse functor is the canonical restricted derived direct image `Ra_*`. -/

end CategoryTheory.SimplicialObject.Augmented
