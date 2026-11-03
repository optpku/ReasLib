/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GradedMap
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TensorUnit

/-!
# The graded algebra of the actual Serre twisting sheaves

The objects are the associated sheaves of the translated regular grading.
The unit is the constant fraction1, and multiplication is multiplication of
homogeneous localized fractions at every point. Neither the modules nor their
algebra operations are supplied as arbitrary presentation data.
-/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
noncomputable section
universe u v

namespace AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra

variable {R : Type v} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

/-- A degree-zero regular-module fraction is the same fraction in the homogeneous ring
localization. This existence proof uses the input's defining membership, not an admitted
surjectivity theorem. -/
theorem exists_zeroLocalization (P : Submonoid A) (s : LocalizedModule P A)
    (hs : ∃ i, ∃ m : 𝒜 i, ∃ t : 𝒜 i, ∃ ht : (t : A) ∈ P,
      s = LocalizedModule.mk (m : A) ⟨(t : A), ht⟩) :
    ∃ t : HomogeneousLocalization 𝒜 P, t.val = s := by
  rcases hs with ⟨i, m, t, ht, hs⟩
  refine ⟨HomogeneousLocalization.mk ⟨i, m, t, ht⟩, ?_⟩
  exact hs.symm

end AlgebraicGeometry.Proj.AssociatedModule.CanonicalAlgebra
