/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.Graded.Shift
public import ReasLib.Algebra.Module.Graded.NatToInt
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sections of shifted associated sheaves

Multiplication by a homogeneous scalar gives a morphism between the sheaves associated to
successive shifts of a graded module. Applying global sections supplies the canonical graded
action on the family of shifted section groups.
-/

@[expose] public section

open CategoryTheory
open TopologicalSpace
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Proj.AssociatedModule.ShiftedSections

variable {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]
variable [DirectSum.Decomposition ℳ]

/-- Multiplication by a degree-m scalar preserves the internal degree after shifting the
external index from n to (m : ℤ) + n. -/
theorem mulMapsTo {m : ℕ} (p : 𝒜 m) (n i : ℤ) :
    Set.MapsTo (LinearMap.lsmul A M (p : A))
      (GradedModule.shiftGrading ℳ n i)
      (GradedModule.shiftGrading ℳ ((m : ℤ) + n) i) := by
  intro x hx
  simp only [GradedModule.shiftGrading, Equiv.addRight_symm_apply, neg_neg,
    LinearMap.lsmul_apply] at hx ⊢
  have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) p.property hx
  change (p : A) • x ∈ ℳ ((m : ℤ) + (i + n)) at h
  simpa only [SetLike.mem_coe, add_left_comm] using h

end AlgebraicGeometry.Proj.AssociatedModule.ShiftedSections
