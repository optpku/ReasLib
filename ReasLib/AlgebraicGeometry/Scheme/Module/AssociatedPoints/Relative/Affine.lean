/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Module
public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.RingTheory.Ideal.AssociatedPrime.Relative

/-!
# Relative associated points on affine opens

This file compares the relative assassin of affine-open sections with the relative assassin of a
quasi-coherent scheme module.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.relativeAssassin

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℱ : X.Modules)

/-- The residue-field base change of the sections of a scheme module on an affine open, bundled
as a module over the section ring of that open. -/
noncomputable def sectionsResidueModule
    (U : X.Opens) (V : S.Opens) (e : U ≤ f ⁻¹ᵁ V) (p : PrimeSpectrum (Γ(X, U))) :
    ModuleCat (Γ(X, U)) :=
  let _ : Algebra Γ(S, V) Γ(X, U) := f.sectionsAlgebra V U e
  let _ : Module Γ(S, V) Γ(ℱ, U) := f.sectionsModule V U e ℱ
  let _ : IsScalarTower Γ(S, V) Γ(X, U) Γ(ℱ, U) :=
    IsScalarTower.of_compHom Γ(S, V) Γ(X, U) Γ(ℱ, U)
  ModuleCat.of (Γ(X, U))
    (TensorProduct (Γ(S, V)) (Γ(ℱ, U)) ((p.asIdeal.under (Γ(S, V))).ResidueField))

/-- The relative assassin of affine-open sections over the induced map of section rings. -/
def sections (U : X.Opens) (V : S.Opens) (e : U ≤ f ⁻¹ᵁ V) :
    Set (PrimeSpectrum (Γ(X, U))) :=
  let _ : Algebra Γ(S, V) Γ(X, U) := f.sectionsAlgebra V U e
  let _ : Module Γ(S, V) Γ(ℱ, U) := f.sectionsModule V U e ℱ
  let _ : IsScalarTower Γ(S, V) Γ(X, U) Γ(ℱ, U) :=
    IsScalarTower.of_compHom Γ(S, V) Γ(X, U) Γ(ℱ, U)
  _root_.relativeAssassin (Γ(S, V)) (Γ(X, U)) (Γ(ℱ, U))

/-- A prime belongs to the relative assassin of affine-open sections exactly when it is
associated to the corresponding residue-field base change of the section module. -/
@[simp]
theorem mem_sections_iff
    (U : X.Opens) (V : S.Opens) (e : U ≤ f ⁻¹ᵁ V) (p : PrimeSpectrum (Γ(X, U))) :
    p ∈ sections f ℱ U V e ↔
      p.asIdeal ∈ associatedPrimesOfModule (Γ(X, U)) (sectionsResidueModule f ℱ U V e p) := by
  rfl

end AlgebraicGeometry.Scheme.Modules.relativeAssassin
