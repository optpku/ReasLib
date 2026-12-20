/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpenFactorization
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.RingTheory.GradedAlgebra.Veronese.Basic

/-!
# Section maps from Veronese rings along degree-open factorizations

A positive-degree factorization into a projective spectrum determines degreewise pullback maps
from a Veronese ring.  An explicit multiplicatively coherent comparison between the pulled-back
twists and tensor powers assembles these maps into a homomorphism to the tensor-power section
ring.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.DegreeOpenFactorization

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {Y : Scheme.{u}}

/-- The top-open sections of an actual twist pulled back along the morphism determined by a
degree-open factorization. -/
abbrev pullbackTwistSection (P : ProjTwistPresentation 𝒜)
    (x : DegreeOpenFactorization 𝒜 Y) (n : ℤ) : Type u :=
  ((Scheme.Modules.pullback (x.toProj 𝒜)).obj (P.actualTwist n)).val.obj
    (op (⊤ : Y.Opens))

/-- The pulled-back actual-twist sections in the degrees selected by a Veronese grading. -/
abbrev pullbackVeroneseTwistSection (P : ProjTwistPresentation 𝒜)
    (x : DegreeOpenFactorization 𝒜 Y) (n : ℕ) : Type u :=
  pullbackTwistSection 𝒜 P x (n * x.degree)

/-- The pullback of the chosen degree twist along the morphism determined by a degree-open
factorization. -/
abbrev lineBundle (P : ProjTwistPresentation 𝒜)
    (x : DegreeOpenFactorization 𝒜 Y) : Y.Modules :=
  (Scheme.Modules.pullback (x.toProj 𝒜)).obj (P.actualTwist x.degree)

namespace TwistComparison

end TwistComparison

end AlgebraicGeometry.Proj.DegreeOpenFactorization
