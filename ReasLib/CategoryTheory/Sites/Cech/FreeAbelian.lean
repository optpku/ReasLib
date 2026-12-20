/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import ReasLib.CategoryTheory.Functor.FreeAbelianYoneda
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Free-abelian Čech cover complexes

This module owns the Čech simplicial formal coproduct built from the iterated fibre products of a
fixed-target family.  It keeps the product hypothesis local to that family, then applies the
free-abelian Yoneda functor to obtain the chain complex used to resolve a Čech cover.
-/

@[expose] public section

noncomputable section

universe w u v

namespace CategoryTheory

open Limits Opposite AlgebraicTopology

/-- A fixed-target family has all finite iterated fibre products needed for its Čech nerve. -/
@[stacks 03AS "iterated fibre products for a fixed-target family"]
class HasIteratedFiberProducts {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) : Prop where
  hasProduct : ∀ p : ℕ, ∀ f : Fin (p + 1) → ι, HasProduct (family ∘ f)

/-- Finite products in the slice provide the iterated fibre products of every fixed-target family.
-/
@[stacks 03AS "finite-product instance for iterated fibre products"]
instance hasIteratedFiberProducts_of_hasFiniteProducts {C : Type u} [Category.{v} C] {U : C}
    {ι : Type w} (family : ι → Over U) [HasFiniteProducts (Over U)] :
    HasIteratedFiberProducts family where
  hasProduct := fun _ _ => inferInstance

/-- The selected product of a tuple in a family with iterated fibre products. -/
@[stacks 03AS "selected family product"]
abbrev familyHasProduct {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] (p : ℕ)
    (f : Fin (p + 1) → ι) : HasProduct (family ∘ f) :=
  HasIteratedFiberProducts.hasProduct p f

/-- The degree-`p` formal coproduct of iterated fibre products of a fixed-target family. -/
@[stacks 03AS "degreewise family power"]
noncomputable def familyPower {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] (p : ℕ) :
    FormalCoproduct.{w} (Over U) where
  I := Fin (p + 1) → ι
  obj f :=
    -- Pin the selected family product; an ambient finite-product instance may be a different
    -- non-definitional choice.
    -- Local instance justification (defeq pin): selected source product for `familyPower`.
    letI := familyHasProduct family p f
    ∏ᶜ (family ∘ f)

/-- The projection from a degree-`p` family power to its `a`-th member of the original family. -/
@[stacks 03AS "family power projection"]
noncomputable def familyPowerProjection {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] (p : ℕ) (a : Fin (p + 1)) :
    familyPower family p ⟶ FormalCoproduct.mk ι family where
  f i := i a
  φ i :=
    -- Reuse the product witness selected by `familyPower`; changing it here would change the
    -- source object definitionally and would no longer describe its canonical projection.
    -- Local instance justification (defeq pin): selected source product for the projection.
    letI := familyHasProduct family p i
    Pi.π (family ∘ i) a

/-- Reindex an iterated-fibre-product formal coproduct along a map of finite index tuples. -/
@[stacks 03AS "family power reindexing"]
noncomputable def familyMapPower {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
    (family : ι → Over U) [HasIteratedFiberProducts family] {p q : ℕ}
    (g : Fin (p + 1) → Fin (q + 1)) :
    familyPower family q ⟶ familyPower family p where
  f i := i ∘ g
  φ i :=
    -- Both witnesses must agree with the source and target objects selected by `familyPower`.
    -- Local instance justification (defeq pin): selected source product for the reindexing map.
    letI := familyHasProduct family q i
    -- Local instance justification (defeq pin): selected target product for the reindexing map.
    letI := familyHasProduct family p (i ∘ g)
    Pi.lift (fun a ↦ Pi.π (family ∘ i) (g a))

end CategoryTheory
