/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.AffineSpace.AdditiveGroup
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.RingTheory.MvPolynomial.PthPowerKernel

/-!
# Homogeneous p-th-power kernel group schemes

This module constructs the closed additive subgroup scheme defined by the homogeneous relation
`X₀ ^ p + α * X₁ ^ p` and records its geometric properties over a field of characteristic `p`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry MonoidalCategory CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry.PthPowerKernel

open AffineSpace
open MvPolynomial.PthPowerKernel

/-- The homogeneous p-th-power kernel viewed as a scheme over `Spec k`. -/
def over {k : Type u} [CommRing k] (p : ℕ) (α : k) :
    Over (Spec (CommRingCat.of.{u} k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (Ring p α))))

/-- The underlying affine scheme `V(X₀ ^ p + α * X₁ ^ p)`. -/
abbrev scheme {k : Type u} [CommRing k] (p : ℕ) (α : k) : Scheme :=
  (over p α).left

/-- The structure morphism of `scheme p α` to `Spec k`. -/
abbrev toBase {k : Type u} [CommRing k] (p : ℕ) (α : k) :
    scheme p α ⟶ Spec (CommRingCat.of.{u} k) :=
  (over p α).hom

/-- The affine plane over `Spec k` equipped with coordinatewise addition. -/
abbrev ambient {k : Type u} [CommRing k] : Over (Spec (CommRingCat.of.{u} k)) :=
  Scheme.asOver (𝔸(ULift.{u} (Fin 2); Spec (CommRingCat.of.{u} k)))
    (Spec (CommRingCat.of.{u} k))

/-- The quotient-presentation morphism into `Spec k[X₀, X₁]`. -/
def inclusionToSpec {k : Type u} [CommRing k] (p : ℕ) (α : k) :
    scheme p α ⟶ Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin 2)) k)) :=
  Spec.map (CommRingCat.ofHom
    (Ideal.Quotient.mk (Ideal.span ({relation p α} :
      Set (MvPolynomial (ULift.{u} (Fin 2)) k))))
  )

/-- The quotient presentation is a closed immersion into `Spec k[X₀, X₁]`. -/
instance inclusionToSpec_isClosedImmersion {k : Type u} [CommRing k] (p : ℕ) (α : k) :
    IsClosedImmersion (inclusionToSpec p α) := by
  let I : Ideal (CommRingCat.of (MvPolynomial (ULift.{u} (Fin 2)) k)) :=
    Ideal.span ({relation p α} : Set (MvPolynomial (ULift.{u} (Fin 2)) k))
  change IsClosedImmersion
      ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
        Spec (CommRingCat.of ((MvPolynomial (ULift.{u} (Fin 2)) k) ⧸ I)) ⟶
          Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin 2)) k)))
  simpa [I] using
    (IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective)

section GroupStructure

variable (p : ℕ) {k : Type u} [CommRing k] (α : k)

/-- The unit of the additive group scheme factored through the p-th-power kernel. -/
def oneLeft [Fact p.Prime] :
    (𝟙_ (Over (Spec (CommRingCat.of.{u} k)))).left ⟶ scheme p α :=
  let I : Ideal (CommRingCat.of (MvPolynomial (ULift.{u} (Fin 2)) k)) :=
    Ideal.span ({relation p α} : Set (MvPolynomial (ULift.{u} (Fin 2)) k))
  let φ : MvPolynomial (ULift.{u} (Fin 2)) k →+* k :=
    MvPolynomial.eval₂Hom (RingHom.id k) (fun _ ↦ 0)
  let φbar : Ring p α →+* k :=
    Ideal.Quotient.lift I φ <| by
      intro r hr
      rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
      have hφ : φ (relation p α) = 0 := by
        change MvPolynomial.eval₂ (RingHom.id k) (fun _ ↦ (0 : k)) (relation p α) = 0
        rw [eval_relation]
        have hp : p ≠ 0 := Nat.Prime.ne_zero (Fact.out : Nat.Prime p)
        simp [zero_pow hp]
      rw [map_mul, hφ, zero_mul]
  Spec.map (CommRingCat.ofHom φbar)

/-- Coordinatewise inversion on the affine plane factored through the p-th-power kernel. -/
def invLeft :
    (over p α).left ⟶ scheme p α :=
  let I : Ideal (CommRingCat.of (MvPolynomial (ULift.{u} (Fin 2)) k)) :=
    Ideal.span ({relation p α} : Set (MvPolynomial (ULift.{u} (Fin 2)) k))
  let ψ : MvPolynomial (ULift.{u} (Fin 2)) k →+* Ring p α :=
    MvPolynomial.eval₂Hom (algebraMap k (Ring p α))
      (fun i ↦ -Ideal.Quotient.mk I (MvPolynomial.X i))
  let ψbar : Ring p α →+* Ring p α :=
    Ideal.Quotient.lift I ψ <| by
      intro r hr
      rcases Ideal.mem_span_singleton.mp hr with ⟨s, rfl⟩
      have hψ :
          ψ (relation p α) = 0 := by
        change MvPolynomial.eval₂ (algebraMap k (Ring p α))
            (fun i ↦ -Ideal.Quotient.mk I (MvPolynomial.X i)) (relation p α) = 0
        rw [eval_relation]
        have hneg0 :
            (-(Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (0 : Fin 2))))) ^ p =
              (-1) ^ p * Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (0 : Fin 2))) ^ p := by
          exact neg_pow
            (Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (0 : Fin 2)))) p
        have hneg1 :
            (-(Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (1 : Fin 2))))) ^ p =
              (-1) ^ p * Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (1 : Fin 2))) ^ p := by
          exact neg_pow
            (Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (1 : Fin 2)))) p
        rw [hneg0, hneg1]
        have hrel' :
            Ideal.Quotient.mk I
                (MvPolynomial.X (ULift.up (0 : Fin 2)) ^ p +
                  MvPolynomial.C α * MvPolynomial.X (ULift.up (1 : Fin 2)) ^ p) =
              (0 : Ring p α) := by
          simpa [I, relation] using quotient_relation_eq_zero (k := k) p α
        have hC :
            Ideal.Quotient.mk I (MvPolynomial.C α) = algebraMap k (Ring p α) α := by
          rfl
        have hrel :
            Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (0 : Fin 2))) ^ p +
                algebraMap k (Ring p α) α *
                  Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (1 : Fin 2))) ^ p =
              (0 : Ring p α) := by
          simpa [map_add, map_mul, map_pow, hC] using hrel'
        calc
          (-1) ^ p * Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (0 : Fin 2))) ^ p +
              algebraMap k (Ring p α) α *
                ((-1) ^ p * Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (1 : Fin 2))) ^ p)
            = (-1) ^ p *
                (Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (0 : Fin 2))) ^ p +
                  algebraMap k (Ring p α) α *
                    Ideal.Quotient.mk I (MvPolynomial.X (ULift.up (1 : Fin 2))) ^ p) := by
                ring_nf
          _ = 0 := by rw [hrel, mul_zero]
      rw [map_mul, hψ, zero_mul]
  Spec.map (CommRingCat.ofHom ψbar)

variable [Fact p.Prime] [CharP k p]

end GroupStructure

end AlgebraicGeometry.PthPowerKernel
