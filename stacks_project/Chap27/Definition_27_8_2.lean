/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.StandardOpenCover
import StacksCheckRecall

@[expose] public section

/-!
# Standard-open covers of `Proj`

The reusable owner for standard-open covers of an arbitrary projective spectrum
lives in `ReasLib.AlgebraicGeometry.ProjectiveSpectrum.StandardOpenCover`.
-/

open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.Proj

universe u v w

variable {A : Type u} {σ : Type v}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable (f : A)

/- Definition 27.8.2: for a homogeneous positive-degree element `f` of a graded ring, a standard
open cover of `D₊(f)` is a finite family of homogeneous positive-degree standard opens whose
union is `D₊(f)`. -/
@[stacks 01M5] #check
  (AlgebraicGeometry.Proj.StandardOpenCoverOf.{u, v, w} 𝒜 f : Type (max u (w + 1)))

#check
  (AlgebraicGeometry.Proj.StandardOpenCoverOf.opens :
    (𝒰 : AlgebraicGeometry.Proj.StandardOpenCoverOf 𝒜 f) →
      𝒰.index → TopologicalSpace.Opens (Proj 𝒜))

end AlgebraicGeometry.Proj
