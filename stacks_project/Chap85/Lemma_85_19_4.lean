/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.CartesianDerivedEquivalence
import StacksCheckRecall

/-!
# Lemma 85.19.4

Let `C` be a site with fibre products and `X` an object of `C`. Let `K` be a
hypercovering of `X`. If `A` is the weak Serre subcategory of cartesian abelian
sheaves on `(C / K)_total`, then `a⁻¹` implements an equivalence
`D⁺(C / X) ≌ D_A⁺((C / K)_total)` with quasi-inverse `Ra_*`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty
open Functor

open scoped SemiRepresentableFamily Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.Hypercovering

variable {C : Type u} [Category.{v} C]
variable [h_pb : HasPullbacks C]
include h_pb
variable (J : GrothendieckTopology C) (X : C) 
variable [HasSheafify (J.over X) AddCommGrpCat.{max w u v}]

/- Lemma 85.19.4: Derived inverse image along a hypercovering of an object induces
the bounded-below cartesian derived equivalence, with quasi-inverse the derived
direct image. -/

end CategoryTheory.Hypercovering
