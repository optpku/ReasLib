/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.CoherentCohomology

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
noncomputable section

universe u

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜] [IsNoetherianRing A]

/- Lemma 30.15.1 (Noetherianity): the projective spectrum of a Noetherian graded ring is Noetherian. -/

variable (F : (Proj 𝒜).Modules) [F.IsCoherent]

/- Lemma 30.15.1 (1): every coherent module is a quotient of a finite coproduct of canonical
twisting sheaves. -/

variable (i : ℕ)

/- Lemma 30.15.1 (2): cohomology is finite over the degree-zero ring for the scalar action
induced by the structure morphism. -/

variable (hi : 0 < i)

/- Lemma 30.15.1 (3): positive-degree cohomology of sufficiently positive canonical tensor
twists vanishes. -/

variable (k : ℤ)

/- Lemma 30.15.1 (4): every truncation of the canonically acted-on graded module of global
sections of the canonical tensor twists is finite over the graded ring. -/

