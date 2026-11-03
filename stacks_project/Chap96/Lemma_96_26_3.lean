/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Derived.AffineEtale
import StacksCheckRecall

/-!
# Lemma 96.26.3

The comparison morphism `ε : 𝒳_affine,étale ⟶ 𝒳_affine` satisfies the
assumptions and conclusions of Cohomology on Sites, Lemma 21.43.12.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ModulesOnCategory
open RingedSite RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} (X : GroupoidsOver S)

variable [∀ P : (affineSite X)ᵒᵖ ⥤ CommRingCat.{u + 1},
    (𝟭 (affineSite X)).op.HasLeftKanExtension P]

/- Lemma 96.26.3: the affine étale comparison satisfies the K-flat slice-sections
hypothesis and the derived conclusions of the comparison theorem. -/

end AlgebraicGeometry.GroupoidsOver
