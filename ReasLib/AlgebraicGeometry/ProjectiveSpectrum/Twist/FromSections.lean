/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOpenSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorPower.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.Basic

/-!
# Morphisms to projective spectra from graded section maps

A grading-preserving homomorphism from a Veronese ring to the tensor-power section ring of an
invertible module determines a morphism to the corresponding positive-degree open of a projective
spectrum.  Compatibility is expressed using coherent comparisons of twists with tensor powers.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {Y : Scheme.{u}}

namespace Proj.DegreeOpenFactorization

end Proj.DegreeOpenFactorization

end AlgebraicGeometry
