/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.NoncommCompactTensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CompactCharacters
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import ReasLib.Algebra.Homology.DerivedCategory.Ext.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Injective.Baer.Transfinite
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Adjunction
public import ReasLib.CategoryTheory.Action.ModuleCat.Cofree.Adjunction
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.ChangeOfScalars
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Translation laws for residual coinvariants

For a compact left module with a group action `ρ`, translation by `a * b`
applies `ρ b` first and then `ρ a`. Translation by `a` intertwines the action
of `b` with that of `a * b * a⁻¹`. These are the action identities used for
residual coinvariants.
-/

@[expose] public section
open CategoryTheory
noncomputable section
universe u

namespace NoncommResidualCoinvariants

variable (R G Γ Q : Type u) [Ring R] [Finite R]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
variable [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
variable (φ : G →ₜ* Γ) (ψ : Γ →ₜ* Q)
variable (hexact : MonoidHom.range φ.toMonoidHom = MonoidHom.ker ψ.toMonoidHom)
variable (hsurj : Function.Surjective ψ)

omit [Finite R] [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- Categorical composition gives the real multiplication order on coefficients. -/
theorem translate_mul (M : NoncommCompactRepresentation.Cat R Γ) (a b : Γ)
    (m : M.obj.V.toModule) :
    (show _ →L[R] _ from (M.obj.ρ (a * b)).asHom) m =
      (show _ →L[R] _ from (M.obj.ρ a).asHom)
        ((show _ →L[R] _ from (M.obj.ρ b).asHom) m) := by
  rw [map_mul]
  rfl

omit [Finite R] [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- Translations are conjugation-twisted equivariant, with the actual coefficient map. -/
theorem translate_conjugate (M : NoncommCompactRepresentation.Cat R Γ) (a b : Γ)
    (m : M.obj.V.toModule) :
    (show _ →L[R] _ from (M.obj.ρ a).asHom)
        ((show _ →L[R] _ from (M.obj.ρ b).asHom) m) =
      (show _ →L[R] _ from (M.obj.ρ (a * b * a⁻¹)).asHom)
        ((show _ →L[R] _ from (M.obj.ρ a).asHom) m) := by
  rw [← translate_mul, ← translate_mul]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

end NoncommResidualCoinvariants
