/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology.IdealPower.Quotient
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory

universe u

-- Local instance justification (defeq pin): `HasInjectiveResolutions` and `higherDirectImage` pin the Abelian-induced `Preadditive`/`HasZeroMorphisms` instances for defeq of `cohomologyOver`.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

/- Lemma 69.22.4 (1): in Situation 69.22.1, for every p ≥ 0 there exists c₁ ≥ 0
such that for all n ≥ c₁ the kernel of H^p(X, F) ⟶ H^p(X, F / I^n F) is contained
in I^(n-c₁) H^p(X, F). -/

/- Lemma 69.22.4 (2): in Situation 69.22.1, the inverse system
(H^p(X, F / I^n F))_{n ∈ ℕ} satisfies the Mittag-Leffler condition. -/

/- Lemma 69.22.4 (3): in Situation 69.22.1, for every p and n there exists
c₂(n) ≥ n such that for all k ≥ c₂(n) the image of
H^p(X, F / I^k F) ⟶ H^p(X, F / I^n F) equals the image of
H^p(X, F) ⟶ H^p(X, F / I^n F). -/

