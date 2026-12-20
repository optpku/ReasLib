/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.Injective
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functorial Bounded-Below Injective Resolutions

This leaf owns noncanonical choices of bounded-below injective resolutions and
their functorial realization in the bounded-below homotopy category. The
termwise-injective homotopy subcategory itself remains in `Injective.lean`.
-/

open CategoryTheory
open CategoryTheory.ObjectProperty

universe v u

namespace CategoryTheory.HomotopyCategory.Plus

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]

/-- A functorial bounded-below injective resolution. Its
comparison maps are quasi-isomorphisms in the bounded-below homotopy category.
-/
@[stacks 013W]
structure InjectiveResolutionFunctor where
  /-- The resolution functor into bounded-below injective homotopy objects. -/
  toFunctor : HomotopyCategory.Plus 𝒜 ⥤ Injective 𝒜
  /-- The natural quasi-isomorphism from a complex to its resolution. -/
  ι : 𝟭 (HomotopyCategory.Plus 𝒜) ⟶ toFunctor ⋙ Injective.ι 𝒜
  /-- Every component of the comparison morphism is a quasi-isomorphism. -/
  quasiIso_app (K : HomotopyCategory.Plus 𝒜) :
    HomotopyCategory.Plus.quasiIso 𝒜 (ι.app K)

namespace InjectiveResolutionFunctor

variable {𝒜}

/-- A functor into bounded-below injective homotopy objects and a natural comparison
with quasi-isomorphism components define a functorial injective resolution. -/
def ofComparison (F : HomotopyCategory.Plus 𝒜 ⥤ Injective 𝒜)
    (comparison : 𝟭 (HomotopyCategory.Plus 𝒜) ⟶ F ⋙ Injective.ι 𝒜)
    (h_quasiIso : ∀ K, HomotopyCategory.Plus.quasiIso 𝒜 (comparison.app K)) :
    InjectiveResolutionFunctor 𝒜 :=
  { toFunctor := F, ι := comparison, quasiIso_app := h_quasiIso }

end InjectiveResolutionFunctor

end CategoryTheory.HomotopyCategory.Plus

namespace CochainComplex

variable (𝒜 : Type u) [Category.{v} 𝒜] [Abelian 𝒜]

/-- A choice of a bounded-below injective resolution for every
bounded-below cochain complex. This is deliberately data, not a functor:
functoriality is supplied separately by `InjectiveResolutionFunctor`. -/
@[stacks 013W]
abbrev InjectiveResolutionChoice :=
  (K : CochainComplex.Plus 𝒜) → InjectiveResolution K.obj

namespace InjectiveResolutionChoice

end InjectiveResolutionChoice

end CochainComplex

namespace CategoryTheory.HomotopyCategory.Plus.Injective

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

end CategoryTheory.HomotopyCategory.Plus.Injective

namespace CategoryTheory.HomotopyCategory.Plus.InjectiveResolutionFunctor

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

end CategoryTheory.HomotopyCategory.Plus.InjectiveResolutionFunctor
