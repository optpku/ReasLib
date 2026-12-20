/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.StageConnection
public import ReasLib.AlgebraicGeometry.Crystalline.Completed.CoefficientMap
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Algebra.Homology.TotalComplex
public import ReasLib.Algebra.Homology.ComplexShapeSigns.Nat
public import ReasLib.AlgebraicGeometry.Crystalline.Cech.Cosimplicial

/-!
# Ordered Čech indices

An ordered Čech index of degree `n` is a strictly increasing tuple of `n + 1`
members of the cover. Reindexing arbitrary tuples by simplex maps preserves
identities and composes contravariantly.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CrystallineModuleSheaf CechCrisCover CechCrisEnvelope
open AlgebraicGeometry.Scheme.Crystalline
universe u
namespace CrystallineSimplexPDComplex

variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} {γA : DividedPowers IA}
variable {I : (Spec.{u} (.of A)).IdealSheafData}
variable {γS : ∀ V : (Spec.{u} (.of A)).affineOpens, DividedPowers (I.ideal V)}
variable {hc : ∀ (V : (Spec.{u} (.of A)).affineOpens) (a : Γ(Spec (.of A), V)),
  (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen a))
    ((Spec (.of A)).presheaf.map (homOfLE ((Spec (.of A)).basicOpen_le a)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme} {c : CechCrisCover x₀}

variable (hp : ∀ U : X.affineOpens, IsNilpotent (p : Γ(X, U)))
variable (hI : Affine.idealCompatible IA I) (hγ : Affine.dividedPowersCompatible IA γA I γS)

/-- Reindexing by an identity leaves the actual tuple unchanged. -/
theorem reindex_identity (n : SimplexCategory) (σ : Fin (n.len + 1) → c.Λ) :
    reindex (𝟙 n) σ = σ := rfl

/-- Reindexing composes contravariantly on tuples. -/
theorem reindex_composition {l n m : SimplexCategory} (f : l ⟶ n) (g : n ⟶ m)
    (σ : Fin (m.len + 1) → c.Λ) : reindex f (reindex g σ) = reindex (f ≫ g) σ := rfl

variable [LinearOrder c.Λ] [Fintype c.Λ]

/-- Ordered Čech indices; only strictly increasing tuples contribute. -/
abbrev indices (n : ℕ) := {σ : Fin (n + 1) → c.Λ // StrictMono σ}

end CrystallineSimplexPDComplex
