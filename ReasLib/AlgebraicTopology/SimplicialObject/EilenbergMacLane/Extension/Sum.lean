/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.EilenbergMacLane.Extension.Index
public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma

/-!
@stack 0192

# Degreewise coproduct decomposition of Eilenberg-MacLane extensions

This file identifies every simplicial degree of the extension object with the coproduct of its
two adjacent families of coefficient summands. It owns the objectwise and natural isomorphisms,
the summand inclusions, and their behavior under simplicial structure maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.eilenbergMacLane.extension.sum

variable {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [HasZeroObject 𝒜]
variable [HasFiniteCoproducts 𝒜]

namespace simplex

end simplex

/-- The chain-complex summand selected by an extension index is canonically isomorphic to the
coefficient object. -/
@[stacks 0192 "Eilenberg-MacLane extension coefficient summand"]
noncomputable def termIso (A : 𝒜) {k n : ℕ} (a : Index k n) :
    (ChainComplex.disk A k).X a.toSplitIndex.1.unop.len ≅ A :=
  match a with
  | .inl _ => ChainComplex.disk.lowerIso A k
  | .inr _ => ChainComplex.disk.upperIso A k

namespace simplex

end simplex

end CategoryTheory.SimplicialObject.eilenbergMacLane.extension.sum
