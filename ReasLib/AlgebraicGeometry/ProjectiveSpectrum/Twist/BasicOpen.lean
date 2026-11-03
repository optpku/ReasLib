/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Invertible
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Module.Shift
import Mathlib.Tactic.CrossRefAttribute

/-!
# Twisting sheaves on projective basic opens

Canonical twisting sheaves are associated sheaves of translated regular gradings. Explicit
multiplication and module-shift comparisons are specified by their homogeneous-fraction formulas
on standard opens.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u v

namespace AlgebraicGeometry

section Restriction

variable {A : Type u} {σ : Type u}
variable [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The module restriction functor from a projective spectrum to one of its basic opens. -/
abbrev basicOpenRestrict (f : A) :
    (Proj 𝒜).Modules ⥤ (Proj.basicOpen 𝒜 f).toScheme.Modules :=
  Scheme.Modules.restrictFunctor (Proj.basicOpen 𝒜 f).ι

end Restriction

namespace Proj.AssociatedModule

section TwistingSheaf

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

end TwistingSheaf

variable {A M : Type u} [CommRing A]
variable [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

namespace TwistMultiplication

end TwistMultiplication

namespace ShiftComparison

end ShiftComparison

end Proj.AssociatedModule

namespace Proj.AssociatedModule

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

namespace Twist

end Twist

namespace TwistMultiplication

end TwistMultiplication

namespace TwistAction

end TwistAction

end Proj.AssociatedModule

end AlgebraicGeometry
