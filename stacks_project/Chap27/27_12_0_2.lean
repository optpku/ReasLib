/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOpenSections
public import stacks_project.Chap27.«27_12_0_1»
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {A : Type u} {σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

variable (P : ProjTwistPresentation 𝒜) (d : ℕ) (hd : 1 ≤ d)

/- 27.12.0.2: the d-Veronese ring maps to the tensor-power section ring
Γ_*(U_d, 𝒪_{U_d}(d)) on the fixed degree open U_d = Proj.degreeOpen 𝒜 d. -/

end

end AlgebraicGeometry
