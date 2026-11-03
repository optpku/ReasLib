/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.InvariantSpectrum.Etale
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry.Scheme.PreRelation

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/- Lemma 39.23.7 (1): for an étale morphism of affine groupoid schemes whose source,
target, and stabilizer squares are cartesian and whose endpoint maps are finite locally
free, the induced homomorphism on rings of invariant functions is étale. -/

/- Lemma 39.23.7 (2): under the same affine, finite-locally-free, cartesian, and étale
hypotheses, the object scheme of the source groupoid is the pullback of the target object
scheme along the induced morphism of invariant spectra. -/

end AlgebraicGeometry.GroupoidScheme
