/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Map
import StacksCheckRecall

/-!
# Lemma 90.19.10

A morphism `φ : ℱ ⟶ 𝒢` of categories cofibered in groupoids over `C_Λ`
satisfying (RS) induces a `k`-linear map `Inf_x0(ℱ) ⟶ Inf_φ(x0)(𝒢)` at any
residue-fibre object `x0`.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat Functor BasedCategory
open scoped Bicategory
open Fiber

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F G : Type v} [Category.{w} F] [Category.{w} G]

/- Lemma 90.19.10: Let φ : ℱ ⟶ 𝒢 be a morphism of categories cofibered in
groupoids over C_Λ satisfying (RS). Let x0 ∈ Ob(ℱ(k)). Then φ induces a
k-linear map Inf_x0(ℱ) ⟶ Inf_φ(x0)(𝒢). -/

