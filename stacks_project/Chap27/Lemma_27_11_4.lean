/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Isomorphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry

section

variable {A B sigma tau : Type u} [CommRing A] [SetLike sigma A] [AddSubgroupClass sigma A]
  [CommRing B] [SetLike tau B] [AddSubgroupClass tau B]
  {calA : Nat → sigma} {calB : Nat → tau} [GradedRing calA] [GradedRing calB]
  {psi : calA →+*ᵍ calB}

/- Lemma 27.11.4: if the graded-piece maps are bijective in all sufficiently large degrees,
then the natural map domain is the full target, the induced map of projective spectra is an
isomorphism, and every induced comparison between integral twists is an isomorphism. -/

end

end AlgebraicGeometry
