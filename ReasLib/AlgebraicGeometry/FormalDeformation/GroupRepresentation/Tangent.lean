/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section
public import ReasLib.CategoryTheory.Fibered.InfinitesimalAutomorphisms
public import ReasLib.AlgebraicGeometry.FormalDeformation.GroupRepresentation
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor
public import Mathlib.CategoryTheory.Elements
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.RepresentationTheory.Homological.GroupCohomology.Ext
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RepresentationTheory.Rep.Iso

/-!
# Tangent space and infinitesimal automorphisms of `Def_{V, ρ0}`

For a finite-dimensional residue representation, `T Def_{V, ρ0}` identifies with `Ext^1_{k[Γ]}(V, V)` and with
`H^1(Γ, End_k(V))`, while `Inf(Def_{V, ρ0})` identifies with `H^0(Γ, End_k(V))`.
-/

@[expose] public section

open CategoryTheory Functor
open scoped DualNumber

noncomputable section

universe u

namespace GroupRepCat

variable (Γ Λ k : Type u) [Group Γ] [CommRing Λ] [IsNoetherianRing Λ] [Field k]
  [Algebra Λ k] [Module.Finite Λ k]
variable {V : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- The residue representation `ρ0`, as a `k`-linear representation of `Γ` on `V`. -/
def residueRepresentation (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) :
    Representation k Γ V :=
  toRepresentation (ofResidue Γ Λ k ρ0)

/-- Unfolding of `residueRepresentation`. -/
theorem residueRepresentation_eq (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) :
    residueRepresentation Γ Λ k ρ0 = toRepresentation (ofResidue Γ Λ k ρ0) := rfl

/-- The conjugation representation of `Γ` on `End_k(V)`. -/
def endRepresentation (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V) :
    Representation k Γ (Module.End k V) :=
  Representation.linHom (residueRepresentation Γ Λ k ρ0) (residueRepresentation Γ Λ k ρ0)

/-- The action of `γ` on `End_k(V)` is conjugation by `ρ0 γ`. -/
theorem endRepresentation_apply (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (γ : Γ) (ψ : Module.End k V) :
    endRepresentation Γ Λ k ρ0 γ ψ =
      residueRepresentation Γ Λ k ρ0 γ ∘ₗ ψ ∘ₗ
        residueRepresentation Γ Λ k ρ0 γ⁻¹ := rfl

/-- Membership in `H^0(Γ, End_k(V))` is commutation with the action `ρ0`. -/
theorem mem_endRepresentation_invariants_iff (ρ0 : Γ →* LinearMap.GeneralLinearGroup k V)
    (ψ : Module.End k V) :
    ψ ∈ (endRepresentation Γ Λ k ρ0).invariants ↔
      ∀ γ : Γ, ψ ∘ₗ (ρ0 γ).val = (ρ0 γ).val ∘ₗ ψ := by
  change (∀ γ, (Representation.linHom (residueRepresentation Γ Λ k ρ0)
    (residueRepresentation Γ Λ k ρ0)) γ ψ = ψ) ↔ _
  exact forall_congr' (fun γ ↦ Representation.linHom.mem_invariants_iff_comm
    (X := Rep.of (residueRepresentation Γ Λ k ρ0))
    (Y := Rep.of (residueRepresentation Γ Λ k ρ0)) ψ γ)

end GroupRepCat
