/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.AlgebraicGeometry.Scheme.Characteristic.Prime
public import ReasLib.AlgebraicGeometry.Crystalline.Functoriality
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Affine base endomorphisms for crystalline Frobenius

An endomorphism `σ : A →+* A` induces a map of the divided-power scheme
setup when the map on `Spec A` preserves the defining ideal sheaf and lies
over the prime-local base. The construction `specSigmaHom` uses ideal
preservation to induce the map on the closed fibre and records its
compatibility with the closed immersion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open Scheme.IdealSheafData

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Crystalline.Frobenius

variable {p : ℕ} [Fact p.Prime]

variable {A : Type u} [CommRing A]
variable (I : (Spec (.of A)).IdealSheafData)
variable (s : Spec (.of A) ⟶ Spec (.of (ULift.{u} (Int.LocalizationAtPrime p))))
variable (σ : A →+* A)
variable (h_ideal : I.comap (Spec.map (CommRingCat.ofHom σ)) ≤ I)
variable (h_over : Spec.map (CommRingCat.ofHom σ) ≫ s = s)

/-- An affine endomorphism preserving the defining ideal and the prime-local
base induces a morphism of divided-power scheme setups. -/
def specSigmaHom : DividedPowerSchemeHom I I s s where
  base := Spec.map (CommRingCat.ofHom σ)
  zeroFiberMap := subschemeMap I I (Spec.map (CommRingCat.ofHom σ))
    (le_map_iff_comap_le.mpr h_ideal)
  zeroFiber_comm := subschemeMap_subschemeι I I (Spec.map (CommRingCat.ofHom σ))
    (le_map_iff_comap_le.mpr h_ideal)
  base_over := h_over
  ideal_compatible := h_ideal

variable [h_quasicoherent : I.toModule.IsQuasicoherent] [Scheme.IsCharP I.subscheme p]
variable (h_p_mem : ∀ V : (Spec (.of A)).affineOpens, (p : Γ(Spec (.of A), V)) ∈ I.ideal V)
variable (h_sigma : ∀ a : A, σ a - a ^ p ∈ Ideal.span ({(p : A)} : Set A))

end AlgebraicGeometry.Scheme.Crystalline.Frobenius
