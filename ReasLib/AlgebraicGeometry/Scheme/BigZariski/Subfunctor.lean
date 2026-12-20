/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Open subfunctors and covers in the big Zariski topology
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.BigZariski.Subfunctor

variable {F : Scheme.{u}ᵒᵖ ⥤ Type v}

/-- An open subscheme `U ⊆ T` represents membership in `H` after pulling back the section `ξ`
when a morphism to `T` factors through `U` exactly when the pulled-back section belongs to `H`.
This is the specification owner for the canonical representing-open API. -/
@[stacks 01JI "representing-open specification"]
def RepresentsOpen (H : CategoryTheory.Subfunctor F) {T : Scheme.{u}}
    (ξ : F.obj (op T)) (U : T.Opens) : Prop :=
  ∀ ⦃T' : Scheme.{u}⦄ (f : T' ⟶ T),
    (∃ lift : T' ⟶ U.toScheme, lift ≫ U.ι = f) ↔
      F.map f.op ξ ∈ H.obj (op T')

/-- A subfunctor is Zariski open when pullback membership is represented by an
open subscheme for every section. -/
@[stacks 01JI]
def IsZariskiOpen (H : CategoryTheory.Subfunctor F) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (ξ : F.obj (op T)), ∃ U : T.Opens, RepresentsOpen H ξ U

/-- The canonical representing open supplied by a Zariski-open subfunctor. Its defining choice is
exposed only through `representingOpen_spec` and the uniqueness API below. -/
@[stacks 01JI "representing open of a Zariski-open subfunctor"]
noncomputable def IsZariskiOpen.representingOpen
    {H : CategoryTheory.Subfunctor F} (hH : IsZariskiOpen H)
    {T : Scheme.{u}} (ξ : F.obj (op T)) : T.Opens :=
  Classical.choose (hH ξ)

variable {I : Type w}

/-- An indexed family is a Zariski cover when every section locally belongs to
the correspondingly indexed subfunctor. -/
@[stacks 01JI]
def IsZariskiCover (H : I → CategoryTheory.Subfunctor F) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (ξ : F.obj (op T)),
    ∃ U : I → T.Opens, IsOpenCover U ∧
      ∀ i, F.map (U i).ι.op ξ ∈ (H i).obj (op (U i).toScheme)

end AlgebraicGeometry.Scheme.BigZariski.Subfunctor
