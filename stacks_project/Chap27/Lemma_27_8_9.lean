/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.QuasiCompact
import StacksCheckRecall

@[expose] public section

universe u v

section

variable {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/- Lemma 27.8.9: `Proj(S)` is quasi-compact if and only if finitely many homogeneous elements
of positive degree span an ideal whose radical contains the irrelevant ideal. -/

end
