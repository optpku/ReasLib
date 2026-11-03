/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Cohomology.Restriction
import StacksCheckRecall

/-!
# Lemma 103.14.3

Restriction preserves global and slice cohomology of abelian sheaves and
modules. The explicit existence hypotheses stand for the Stacks bounded-site
size convention.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

/- Lemma 103.14.3: For an algebraic stack `X` and an abelian sheaf `F` on
`X.etaleTopology`, `H^p(X_étale, F)` agrees with
`H^p(X_lisse,étale, g⁻¹ F)`, where `g⁻¹` is restriction along
`lisseEtaleInclusion`. -/

/- Lemma 103.14.3: For an algebraic stack `X`, an abelian sheaf `F` on
`X.etaleTopology`, and an object `x` of `lisseEtaleSite X`, `H^p(x, F)`
agrees with `H^p(X_lisse,étale / x, g⁻¹ F)`. -/

/- Lemma 103.14.3: For an algebraic stack `X` and an abelian sheaf `F` on
`inheritedFppfTopology X`, `H^p(X_fppf, F)` agrees with
`H^p(X_flat,fppf, g⁻¹ F)`, where `g⁻¹` is restriction along
`flatFppfInclusion`. -/

/- Lemma 103.14.3: For an algebraic stack `X`, an abelian sheaf `F` on
`inheritedFppfTopology X`, and an object `x` of `flatFppfSite X`, `H^p(x, F)`
agrees with `H^p(X_flat,fppf / x, g⁻¹ F)`. -/

/- Lemma 103.14.3: Restriction of étale `𝒪_X`-modules along the lisse-étale ringed morphism
does not change global cohomology. -/

/- Lemma 103.14.3: Restriction of étale `𝒪_X`-modules along the lisse-étale ringed morphism
does not change cohomology on `X_lisse,étale / x`. -/

/- Lemma 103.14.3: Restriction of fppf `𝒪_X`-modules along the flat-fppf ringed morphism
does not change global cohomology. -/

/- Lemma 103.14.3: Restriction of fppf `𝒪_X`-modules along the flat-fppf ringed morphism
does not change cohomology on `X_flat,fppf / x`. -/

end AlgebraicGeometry.AlgebraicStack
