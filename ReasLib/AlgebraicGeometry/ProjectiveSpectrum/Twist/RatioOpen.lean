/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed

/-!
# Ratio opens for twisting sheaves on projective spectra

The ratio open of a positive degree is the union of the projective basic opens defined by
products of homogeneous elements whose degrees differ by that degree. It is characterized as
the greatest open on which the corresponding multiples of the canonical twisting sheaf are
invertible and their multiplication maps are isomorphisms.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

section RatioOpen

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The ratio open of degree `d` is the union of the projective basic opens `D₊(f * g)` for
homogeneous `f` and `g` whose degrees differ by `d`. -/
def projTwistRatioOpen (d : ℕ) : (Proj 𝒜).Opens :=
  ⨆ f : A, ⨆ g : A, ⨆ e : ℕ,
    ⨆ (_ : f ∈ 𝒜 (e + d)), ⨆ (_ : g ∈ 𝒜 e), Proj.basicOpen 𝒜 (f * g)

end RatioOpen

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

namespace Proj.AssociatedModule.TwistMultiplication

end Proj.AssociatedModule.TwistMultiplication

namespace Proj.AssociatedModule.ShiftComparison

variable {M : Type u} [AddCommGroup M] [Module A M]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

end Proj.AssociatedModule.ShiftComparison

end AlgebraicGeometry
