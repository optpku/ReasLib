/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.Crystalline.Cech.Polynomial
public import ReasLib.RingTheory.DividedPowers.Envelope.Completion
public import ReasLib.RingTheory.DividedPowers.Envelope.Universal

/-!
# Reindexing crystalline Čech envelope data

A simplex operator sends a tuple of affine cover indices to the tuple obtained
by precomposing with its order-preserving map. This module defines that
reindexing and brings together the polynomial presentations and divided-power
envelope constructions used for crystalline Čech intersections.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Crystalline
open AlgebraicGeometry.Scheme.Modules
open CrystallineModuleSheaf
open CechCrisCover
open DividedPowers.PAdic

universe u

section EnvelopeData

variable (p : ℕ) [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable (IA : Ideal A) (γA : DividedPowers IA)
variable {I : (Spec.{u} (.of A)).IdealSheafData}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
variable (c : CechCrisCover x₀)

namespace CechCrisEnvelope

end CechCrisEnvelope

end EnvelopeData

section EnvelopeMaps

variable {p : ℕ} [Fact (Nat.Prime p)]
variable {A : Type u} [CommRing A]
variable [Algebra (Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))) A]
variable {IA : Ideal A} {γA : DividedPowers IA}
variable {I : (Spec.{u} (.of A)).IdealSheafData}
variable {γS : ∀ V : (Spec.{u} (.of A)).affineOpens, DividedPowers (I.ideal V)}
variable {h_compatible :
    ∀ (V : (Spec.{u} (.of A)).affineOpens) (f : Γ(Spec (.of A), V)),
      (γS V).IsDPMorphism (γS ((Spec (.of A)).affineBasicOpen f))
        ((Spec (.of A)).presheaf.map
          (homOfLE ((Spec (.of A)).basicOpen_le f)).op).hom}
variable {X : Scheme.{u}} {x₀ : X ⟶ I.subscheme}
variable {c : CechCrisCover x₀}

namespace CechCrisEnvelope

/-- Reindexing of finite tuples along a simplex operator. -/
def reindex {n m : SimplexCategory} (f : n ⟶ m)
    (σ : Fin (m.len + 1) → c.Λ) : Fin (n.len + 1) → c.Λ :=
  fun i => σ (SimplexCategory.Hom.toOrderHom f i)

/-- Reindexing applies the order homomorphism of a simplex operator. -/
theorem reindex_apply {n m : SimplexCategory} (f : n ⟶ m)
    (σ : Fin (m.len + 1) → c.Λ) (i : Fin (n.len + 1)) :
    reindex f σ i = σ (SimplexCategory.Hom.toOrderHom f i) :=
  rfl

end CechCrisEnvelope

end EnvelopeMaps

end
