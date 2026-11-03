/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.SectionsWithSupport.EtaleLocalization
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `Functor.rightDerived`
-- pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `rightDerived`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 69.9.3: an étale morphism that is an isomorphism over a closed subspace preserves
all higher sheaves of sections with support and all cohomology groups with support.
The coefficient sheaf is on the target, as required by pullback and both source formulas. -/

/- The comparison of cohomology groups uses global sections on the actual support. -/

