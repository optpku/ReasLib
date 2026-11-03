/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.RigEtale.Cancellation
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace.RigEtale

/- Lemma 88.20.8: let `S` be a scheme. Let `f : X ⟶ Y` and `g : Y ⟶ Z` be
morphisms of locally Noetherian formal algebraic spaces over `S`. If `g ∘ f`
is rig-étale and `g` is an adic monomorphism, then `f` is rig-étale. In Lean
composition this is: if `f ≫ g` is rig-étale and `g` is an adic monomorphism
(`AlgebraicSpace.representableByAlgebraicSpaces g` together with `Mono g`, in
the sense of Definition 87.23.2), then `f` is rig-étale. -/

end AlgebraicGeometry.FormalAlgebraicSpace.RigEtale
