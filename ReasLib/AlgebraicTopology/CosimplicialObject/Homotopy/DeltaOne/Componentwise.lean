/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.DeltaOne.Endpoint
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Componentwise cosimplicial homotopies

This module defines the product-free, degreewise `Δ[1]`-indexed presentation of a homotopy
between morphisms of cosimplicial objects.  It depends only on the canonical endpoint simplices
of the simplicial interval and does not require cotensors or products in the target category.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]
variable {U V : CosimplicialObject C} {a b : U ⟶ V}

/-- A product-free cosimplicial homotopy from `a` to `b` is a natural family of maps indexed by
the simplices of `Δ[1]`, with the constant endpoints equal to `a` and `b`. -/
@[stacks 0FKJ]
structure DeltaOneHomotopy (a b : U ⟶ V) where
  /-- The degreewise component indexed by a simplex of `Δ[1]`. -/
  hom {n : SimplexCategory} (i : (Δ[1] : SSet.{0}).obj (op n)) : U.obj n ⟶ V.obj n
  /-- Evaluation at the constant `0` simplex recovers `a`. -/
  zero_endpoint (n : SimplexCategory) :
    hom (SSet.deltaOne.endpoint 0 (op n)) = a.app n
  /-- Evaluation at the constant `1` simplex recovers `b`. -/
  one_endpoint (n : SimplexCategory) :
    hom (SSet.deltaOne.endpoint 1 (op n)) = b.app n
  /-- The component family is natural with respect to simplex operators. -/
  naturality {n₁ n₂ : SimplexCategory} (σ : n₁ ⟶ n₂)
      (i : (Δ[1] : SSet).obj (op n₂)) :
    CommSq (U.map σ) (hom ((Δ[1] : SSet).map σ.op i)) (hom i) (V.map σ)

namespace DeltaOneHomotopy

/-- A product-free homotopy evaluates to its component at every simplex of `Δ[1]`. -/
@[stacks 0FKJ "evaluation of a product-free cosimplicial homotopy"]
instance : CoeFun (DeltaOneHomotopy a b) (fun _ ↦ ∀ ⦃n : SimplexCategory⦄,
    (Δ[1] : SSet.{0}).obj (op n) → (U.obj n ⟶ V.obj n)) where
  coe H := fun {_} i ↦ H.hom i

/-- Transport a product-free `Δ[1]`-indexed homotopy along endpoint equalities. -/
@[stacks 0FKJ "endpoint transport for product-free cosimplicial homotopies"]
def cast {a b a' b' : U ⟶ V}
    (ha : a = a') (hb : b = b') (H : DeltaOneHomotopy a b) :
    DeltaOneHomotopy a' b' :=
  ha ▸ hb ▸ H

end DeltaOneHomotopy

end CategoryTheory.CosimplicialObject
