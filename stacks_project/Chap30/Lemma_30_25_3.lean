/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.PushforwardComparison
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 30.25.3: A proper morphism that is an isomorphism away from the vanishing locus of
`K` admits a map from a coherent formal system to the completed pushforward of its
algebraization, with kernel and cokernel annihilated by one power of `K`. -/

