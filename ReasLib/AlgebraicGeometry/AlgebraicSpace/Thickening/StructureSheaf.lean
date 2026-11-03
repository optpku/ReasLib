/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom

/-!
# Spaces-étale structure sheaves of thickenings

A thickening `i : X ⟶ X'` lets `𝒪_{X'}` be viewed as the inverse image sheaf
`i_{spaces,étale}⁻¹ 𝒪_{X'}` on `X_spaces,étale`. Morphisms of thickenings are
compared with this inverse-image form of `(f')^♯`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.Thickening
