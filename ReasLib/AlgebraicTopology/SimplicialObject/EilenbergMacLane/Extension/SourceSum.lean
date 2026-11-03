/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Extension.SourceIndex
public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Extension.Sum
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0192

# Degreewise source-oriented Eilenberg--MacLane extension sums

The underlying extension object is the same `Γ₀` object as in `Extension.Sum`.  Only the labels of
its two-family coproduct are reversed here, so the source-facing inclusion and structure-map
formulas can be used without unfolding the `d₀` convention.  The coproduct isomorphism is
transported along `Index.revEquiv`; no second coproduct construction is introduced.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.extension.source

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜]
variable [HasFiniteCoproducts 𝒜]

namespace simplex

end simplex

end CategoryTheory.SimplicialObject.eilenbergMacLane.extension.source
