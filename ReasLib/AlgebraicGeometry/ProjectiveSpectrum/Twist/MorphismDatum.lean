/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.FromSections

/-!
# Morphism data for projective spectra

A positive-degree Veronese section map to the section ring of an invertible module determines
a morphism to a projective spectrum. This file packages such data and compares presentations
after passage to common multiples of their degrees.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Proj

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

namespace MorphismDatum

variable {T : Scheme.{u}}

end MorphismDatum

namespace DegreeOneMorphismDatum

variable {T : Scheme.{u}}

end DegreeOneMorphismDatum

namespace DegreeOneMorphismDatumClass

variable {T : Scheme.{u}}

end DegreeOneMorphismDatumClass

end AlgebraicGeometry.Proj
