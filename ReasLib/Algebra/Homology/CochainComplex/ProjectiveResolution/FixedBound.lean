/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Basic
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Epi

/-!
# Fixed-Bound Models as Projective Resolutions

This file specializes canonical fixed-upper-bound termwise-projective left models to
cochain-complex projective resolutions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty

universe v u

namespace CochainComplex

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜]

namespace StrictlyLE.TermsIn.QuasiIsoFrom

variable {a : ℤ} {K : CochainComplex 𝒜 ℤ}

/-- Specialize a canonical fixed-upper-bound termwise-projective left model to a projective
resolution. -/
@[stacks 0643 "fixed-bound left model as a projective resolution"]
abbrev toProjectiveResolution
    (R : StrictlyLE.TermsIn.QuasiIsoFrom (isProjective 𝒜) a K) :
    ProjectiveResolution K :=
  R.forgetBound

namespace toProjectiveResolution

end toProjectiveResolution

end StrictlyLE.TermsIn.QuasiIsoFrom

namespace StrictlyLE.TermsIn.QuasiIsoFrom.Epi

variable {a : ℤ} {K : CochainComplex 𝒜 ℤ}

namespace toProjectiveResolution

end toProjectiveResolution

end StrictlyLE.TermsIn.QuasiIsoFrom.Epi

end CochainComplex
