/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Definition
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Mono

/-!
# Fixed-Bound Models as Injective Resolutions

This file specializes canonical fixed-lower-bound termwise-injective right models to
cochain-complex injective resolutions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

universe v u

namespace CochainComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

namespace StrictlyGE.TermsIn.QuasiIsoTo

variable {a : ℤ} {K : CochainComplex 𝒜 ℤ}

/-- Specialize a canonical fixed-lower-bound termwise-injective right model to an injective
resolution. -/
@[stacks 013I "fixed-bound right model as an injective resolution"]
abbrev toInjectiveResolution
    (R : StrictlyGE.TermsIn.QuasiIsoTo (isInjective 𝒜) a K) : InjectiveResolution K :=
  R.forgetBound

namespace toInjectiveResolution

end toInjectiveResolution

end StrictlyGE.TermsIn.QuasiIsoTo

namespace StrictlyGE.TermsIn.QuasiIsoTo.Mono

variable {a : ℤ} {K : CochainComplex 𝒜 ℤ}

namespace toInjectiveResolution

end toInjectiveResolution

end StrictlyGE.TermsIn.QuasiIsoTo.Mono

end CochainComplex

