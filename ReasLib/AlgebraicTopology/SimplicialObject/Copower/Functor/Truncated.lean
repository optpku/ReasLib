/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of truncated simplicial copowers

Truncated simplicial copowers inherit the full object-variable, index-variable, natural
transformation, and bifunctorial API directly from generic indexed coproducts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u e d

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]
variable {n : ℕ}

section ObjectVariable

variable (U : SSet.Truncated.{w} n)
variable {W W' : SimplicialObject.Truncated C n}

/-- The raw component of the truncated copower morphism induced by a morphism in the
truncated simplicial-object variable. -/
@[stacks 017E "truncated copower induced component"]
abbrev copower.homApp
    [HasCopower U W] [HasCopower U W']
    (f : W ⟶ W') (Δ : (SimplexCategory.Truncated n)ᵒᵖ) :
    (copower U W).obj Δ ⟶ (copower U W').obj Δ :=
  Functor.indexedCoprod.homApp U f Δ

/-- The morphism of truncated simplicial copowers induced by a morphism in the truncated
simplicial-object variable. -/
@[stacks 017E "truncated copower morphism in the object variable"]
abbrev copower.hom
    [HasCopower U W] [HasCopower U W']
    (f : W ⟶ W') : copower U W ⟶ copower U W' :=
  Functor.indexedCoprod.hom U f

end ObjectVariable

section ObjectVariableFunctor

variable (U : SSet.Truncated.{w} n)
variable [HasCopowers U C]

/-- The functor in the truncated simplicial-object variable induced by a fixed indexing
truncated simplicial set. -/
@[stacks 017E "truncated copower functor in the object variable"]
abbrev copower.functor : SimplicialObject.Truncated C n ⥤ SimplicialObject.Truncated C n :=
  Functor.indexedCoprod.functor U

end ObjectVariableFunctor

section IndexVariable

variable {U V : SSet.Truncated.{w} n}
variable (X : SimplicialObject.Truncated C n)

/-- The raw component induced on truncated copowers by a morphism of indexing truncated
simplicial sets. -/
@[stacks 017E "truncated copower index-map component"]
abbrev copower.indexHomApp
    [HasCopower U X] [HasCopower V X]
    (a : U ⟶ V) (Δ : (SimplexCategory.Truncated n)ᵒᵖ) :
    (copower U X).obj Δ ⟶ (copower V X).obj Δ :=
  Functor.indexedCoprod.indexHomApp X a Δ

/-- The morphism of truncated copowers induced by a morphism of indexing truncated simplicial
sets. -/
@[stacks 017E "truncated copower morphism in the indexing variable"]
abbrev copower.indexHom
    [HasCopower U X] [HasCopower V X]
    (a : U ⟶ V) : copower U X ⟶ copower V X :=
  Functor.indexedCoprod.indexHom X a

end IndexVariable

section IndexVariableFunctor

variable (X : SimplicialObject.Truncated C n)
variable [X.HasCopowersOf]

/-- The functor in the indexing truncated simplicial set for a fixed truncated simplicial
object. -/
@[stacks 017E "truncated copower functor in the indexing variable"]
abbrev copower.indexFunctor : SSet.Truncated.{w} n ⥤ SimplicialObject.Truncated C n :=
  Functor.indexedCoprod.indexFunctor X

end IndexVariableFunctor

section MixedVariable

variable {U V : SSet.Truncated.{w} n}
variable {X Y : SimplicialObject.Truncated C n}

end MixedVariable

section IndexNaturalTransformation

variable {U V : SSet.Truncated.{w} n}
variable [HasCopowers U C] [HasCopowers V C]

/-- A map of truncated indexing simplicial sets induces a natural transformation between the
corresponding fixed-index copower functors. -/
@[stacks 017E "truncated copower functoriality in the indexing variable"]
abbrev copower.indexHom.natTrans (a : U ⟶ V) :
    copower.functor (C := C) U ⟶ copower.functor (C := C) V :=
  Functor.indexedCoprod.indexHom.natTrans (C := C) a

end IndexNaturalTransformation

/-- `HasCopowers.OfIndex K C` records truncated copowers by every indexing object in the image
of `K`, uniformly in the truncated simplicial-object variable. -/
@[stacks 017E "truncated copowers along an indexing functor"]
abbrev HasCopowers.OfIndex {D : Type d} [Category.{e} D]
    (K : D ⥤ SSet.Truncated.{w} n) (C : Type u) [Category.{v} C] : Prop :=
  Functor.HasIndexedCoprods.OfIndex K C

namespace HasCopowers.OfIndex

end HasCopowers.OfIndex

section Bifunctor

variable {D : Type d} [Category.{e} D]
variable (K : D ⥤ SSet.Truncated.{w} n)
variable [HasCopowers.OfIndex K C]

/-- Truncated copower as a curried bifunctor after restricting the indexing objects along `K`. -/
@[stacks 017E "curried truncated simplicial copower bifunctor"]
abbrev copower.ofIndex :
    D ⥤ SimplicialObject.Truncated C n ⥤ SimplicialObject.Truncated C n :=
  Functor.indexedCoprod.bifunctor (C := C) K

end Bifunctor

section GlobalBifunctor

variable [HasCopowers.OfIndex (𝟭 (SSet.Truncated.{w} n)) C]

/-- Truncated copower as a bifunctor in arbitrary truncated simplicial sets and objects. -/
@[stacks 017E "truncated simplicial copower bifunctor"]
abbrev copower.bifunctor :
    SSet.Truncated.{w} n ⥤
      SimplicialObject.Truncated C n ⥤ SimplicialObject.Truncated C n :=
  copower.ofIndex (C := C) (𝟭 (SSet.Truncated.{w} n))

end GlobalBifunctor

end CategoryTheory.SimplicialObject.Truncated
