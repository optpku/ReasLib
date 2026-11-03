/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.CoherentCohomology
import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Proper
import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian
import ReasLib.RingTheory.GradedAlgebra.GeneratedBy

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable [Algebra.FiniteType (𝒜 0) A] [IsNoetherianRing (𝒜 0)]

/- Lemma 30.14.2 (Noetherianity): if the degree-zero part is Noetherian and finitely many
degree-one elements generate the ring over it, then its projective spectrum is Noetherian. -/

variable (F : (Proj 𝒜).Modules) [F.IsCoherent]

/- Lemma 30.14.2 (1): every coherent module on this projective spectrum is a quotient of a
finite coproduct of canonical twisting sheaves. -/

variable (i : ℕ)

/- Lemma 30.14.2 (2): the cohomology of every coherent module is finite over the degree-zero
ring for the scalar action induced by the structure morphism. -/

variable (hi : 0 < i)

/- Lemma 30.14.2 (3): positive-degree cohomology of sufficiently positive canonical tensor
twists of a coherent module vanishes. -/

variable (k : ℤ)

/- Lemma 30.14.2 (4): every truncation of the canonically acted-on graded module of global
sections of the tensor twists is finite over the graded ring. -/

