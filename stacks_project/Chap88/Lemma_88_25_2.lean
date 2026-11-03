/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlong.EtaleFactorization
import StacksCheckRecall

/-!
# Algebraization of morphisms of completions along a closed subset

A morphism of completions along `T` over a Noetherian affine algebraic space,
coming from a locally finite-type morphism étale off `T`, algebraizes after an
étale localization of the source that is an isomorphism on completions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace completionAlong

/- Lemma 88.25.2: A morphism of completions into a locally finite-type space
étale off the closed subset algebraizes after an affine étale localization
inducing an isomorphism on completions. -/

end completionAlong

end AlgebraicGeometry.AlgebraicSpace
