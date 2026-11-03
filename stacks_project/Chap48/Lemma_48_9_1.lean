/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion.InternalHom
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

noncomputable section

universe u

variable {X Z : RingedSpace.{u}} (i : Z ⟶ X)
variable [RingedSpace.IsClosedImmersion i]

/- Lemma 48.9.1 (1): the functor `homFromStructureSheaf`, representing
`𝒥 ↦ Hom(𝒪_Z, 𝒥)`, is right adjoint to pushforward along the closed immersion `i`. -/

/- Lemma 48.9.1 (2): over `U ⊆ X`, hence over `i ⁻¹ᵁ U ⊆ Z`, the counit identifies
sections of `Hom(𝒪_Z, 𝒥)` bijectively with the sections of `𝒥` annihilated by every
section of the ideal sheaf of `i`. -/

