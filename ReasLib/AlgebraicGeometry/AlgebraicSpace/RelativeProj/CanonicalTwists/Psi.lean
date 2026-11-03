/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists.Algebra
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.AffineSectionMap

/-!
# The canonical graded homomorphism `ψ : π^* 𝒜 ⟶ ⊕_{n ≥ 0} 𝒪_P(n)`

On each affine étale chart of `underline{Proj}_X(𝒜)`, the degree-`n` component is
the pullback of `homogeneousPullbackMap` along the classifying section. These
chart maps descend uniquely through restriction to the affine étale basis.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace SheafOfModules.RingedSite
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

namespace CanonicalHom

end CanonicalHom

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.CanonicalTwists
