/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import ReasLib.Algebra.Group.Action.NatInt
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Module.Basic

/-!
# The sheaf associated to a graded module on `Proj`

This module constructs the associated sheaf from its local fraction description.  A section is a
family in the degree-zero homogeneous localizations at the points of an open which is locally
represented by one homogeneous fraction on a positive-degree standard open.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

noncomputable section

universe uA uσ uτ

namespace AlgebraicGeometry.Proj

variable {A : Type uA} {σ : Type uσ} [CommRing A] [SetLike σ A]
variable [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
variable {M : Type uA} [AddCommGroup M] [Module A M]
variable {τ : Type uτ} [SetLike τ M] [AddSubmonoidClass τ M]
variable (ℳ : ℤ → τ) [SetLike.GradedSMul 𝒜 ℳ]

/-- The carrier of the degree-zero part of a localized `ℤ`-graded module. -/
def degreeZeroLocalizedModuleSet (P : Submonoid A) : Set (LocalizedModule P M) :=
  { z | ∃ (n : ℕ) (m : ℳ (n : ℤ)) (s : 𝒜 n) (hs : (s : A) ∈ P),
      z = LocalizedModule.mk (m : M) ⟨(s : A), hs⟩ }

end AlgebraicGeometry.Proj
