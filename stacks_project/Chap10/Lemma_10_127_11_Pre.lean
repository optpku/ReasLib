/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import stacks_project.Chap10.Lemma_10_127_10
public import ReasLib.RingTheory.DirectLimit.Tail

/-!
# Support for prime-localization transitions in local approximations

@stack 00QV

This compatibility leaf retains only the data and statement interfaces used by
the source-facing approximation and tail constructions.
-/

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w uR uS

section

variable {R : Type uR} {S : Type uS} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]

/-
Domain sampling:
* Primary domain: directed approximation systems for local homomorphisms of local rings in
  commutative algebra.
* Owner declarations inspected in this domain:
  - `DirectedLocalHomApproximation`
  - `DirectedLocalHomApproximation.targetStageBaseChange`
  - `DirectedLocalHomApproximation.stageBaseChangeMap`
  - `RingHom.EssFinitePresentation`
* Best owner abstraction: `DirectedLocalHomApproximation f` is the source-facing approximation
  object; “the transition base-change maps are localizations at prime ideals” is derived
  transition behavior of that owner, not new primitive data from `Lemma_10_127_10`.
* Primitive vs. derived: the directed system, stage rings, local maps, and colimit identifications
  are primitive owner data from `Lemma_10_127_10`; prime-localization transition behavior is a
  property of those canonical base-change maps.
-/

namespace DirectedLocalHomApproximation

end DirectedLocalHomApproximation

variable (f : R →+* S) [IsLocalHom f]

namespace DirectedLocalHomApproximation

end DirectedLocalHomApproximation

end

section SameUniverse

variable {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable (f : R →+* S) [IsLocalHom f]

-- Proof sketch: choose an essentially finitely presented local presentation of `S` over `R`,
-- write `R` as a directed colimit of local rings essentially of finite type over `ℤ`, descend the
-- finitely many generators and relations of the presentation to a sufficiently large stage, and
-- localize at the inverse images of the chosen prime.

/-- Helper for Lemma 10.127.11: the iterated base change of a descended algebra along the
directed system collapses to a single base change. -/
noncomputable def rawTensorCancel
    {Λ : Type u} [Preorder Λ]
    (RStage : Λ → Type u) [∀ i, CommRing (RStage i)]
    (map : ∀ i j, i ≤ j → RStage i →+* RStage j)
    (P₀ : Type u) [CommRing P₀] {i₀ j k : Λ} (hij : i₀ ≤ j) (hik : i₀ ≤ k) (hjk : j ≤ k)
    [Algebra (RStage i₀) P₀]
    (hcomp : (map j k hjk).comp (map i₀ j hij) = map i₀ k hik) :
    letI : Algebra (RStage i₀) (RStage j) := (map i₀ j hij).toAlgebra
    letI : Algebra (RStage i₀) (RStage k) := (map i₀ k hik).toAlgebra
    letI : Algebra (RStage j) (RStage k) := (map j k hjk).toAlgebra
    (P₀ ⊗[RStage i₀] RStage j) ⊗[RStage j] RStage k ≃+* P₀ ⊗[RStage i₀] RStage k :=
  letI : Algebra (RStage i₀) (RStage j) := (map i₀ j hij).toAlgebra
  letI : Algebra (RStage i₀) (RStage k) := (map i₀ k hik).toAlgebra
  letI : Algebra (RStage j) (RStage k) := (map j k hjk).toAlgebra
  letI : IsScalarTower (RStage i₀) (RStage j) (RStage k) :=
    IsScalarTower.of_algebraMap_eq' hcomp.symm
  -- Proof comment: commute the outer factors, commute the inner factors, cancel the middle base
  -- change, and commute back.
  ((Algebra.TensorProduct.comm (RStage j) (P₀ ⊗[RStage i₀] RStage j) (RStage k)).toRingEquiv).trans
    (((Algebra.TensorProduct.congr (AlgEquiv.refl (R := RStage j) (A₁ := RStage k))
      (AlgEquiv.ofRingEquiv
        (f := (Algebra.TensorProduct.comm (RStage i₀) P₀ (RStage j)).toRingEquiv)
        (fun x ↦ Algebra.TensorProduct.comm_tmul (RStage i₀) (1 : P₀) x))).toRingEquiv).trans
      (((Algebra.TensorProduct.cancelBaseChange (RStage i₀) (RStage j) (RStage j) (RStage k)
        P₀).toRingEquiv).trans
        ((Algebra.TensorProduct.comm (RStage i₀) (RStage k) P₀).toRingEquiv)))

/-- L1: assemble a ring map out of a base-change algebra `P ≅ P₀ ⊗ R` from compatible factor maps. -/
noncomputable def descentPsi
    {R₀ P₀ R' P' C : Type u} [CommRing R₀] [CommRing P₀] [CommRing R'] [CommRing P'] [CommRing C]
    [Algebra R₀ P₀] [Algebra R₀ R'] [Algebra R₀ C] [Algebra R' P']
    (e : P₀ ⊗[R₀] R' ≃ₐ[R'] P') (fP₀ : P₀ →ₐ[R₀] C) (fR : R' →ₐ[R₀] C) : P' →+* C :=
  (Algebra.TensorProduct.productMap fP₀ fR).toRingHom.comp e.symm.toRingHom

/-- Helper for Lemma 10.127.11: two equal `R`-algebra structures on the left tensor factor give a
ring isomorphism of the resulting base-change rings. (Used to bridge the record's
`(stageMap).toAlgebra` view with the canonical localization algebra, which are equal as instances
but not definitionally so.) -/
def tensorRingEquivOfAlgEq {R Sj Rk : Type u}
    [CommRing R] [CommRing Sj] [CommRing Rk] [Algebra R Rk]
    (alg1 alg2 : Algebra R Sj) (halg : alg1 = alg2) :
    (letI := alg1; (Sj ⊗[R] Rk)) ≃+* (letI := alg2; (Sj ⊗[R] Rk)) :=
  match halg with
  | rfl => RingEquiv.refl _

/-- The reverse bridge of `tensorRingEquivOfAlgEq` as a named ring hom. Keeping this bridge
outside the large transition proof avoids re-synthesizing the tensor-product semiring instances
from the expanded owner record. -/
noncomputable def tensorRingHomOfAlgEqSymm {R Sj Rk : Type u}
    [CommRing R] [CommRing Sj] [CommRing Rk] [Algebra R Rk]
    (alg1 alg2 : Algebra R Sj) (halg : alg1 = alg2) :
    (letI := alg2; Sj ⊗[R] Rk) →+* (letI := alg1; Sj ⊗[R] Rk) :=
  (tensorRingEquivOfAlgEq alg1 alg2 halg).symm.toRingHom

/-- Tensor on the left by an explicit algebra hom and on the right by the identity, named so
transition proofs do not repeatedly synthesize the same map. -/
noncomputable def tensorMapLeft {R A B C : Type u}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] (φ : A →ₐ[R] C) :
    A ⊗[R] B →+* C ⊗[R] B :=
  (Algebra.TensorProduct.map φ (AlgHom.id R B)).toRingHom

/-- Helper for Lemma 10.127.11: the canonical localized target stage attached to a raw
tail stage and its comparison map to `S`. -/
abbrev localizedTailStage
    {Λ : Type u}
    (G : Λ → Type u) [∀ i, CommRing (G i)]
    (σ : (i : Λ) → G i →+* S) (i : Λ) : Type u :=
  Localization.AtPrime (Ideal.comap (σ i) (IsLocalRing.maximalIdeal S))

/-- Helper for Lemma 10.127.11: the raw descended tensor stage over a tail index. -/
abbrev descendedTailRawStage
    (A₀ : DirectedLocalHomApproximation.{u, u, u} (RingHom.id R))
    (i₀ : A₀.Λ) (P₀ : Type u) [CommRing P₀] [Algebra (A₀.RStage i₀) P₀]
    (j : Set.Ici i₀) : Type u :=
  letI : Algebra (A₀.RStage i₀) (A₀.RStage j.1) := (A₀.map i₀ j.1 j.2).toAlgebra
  P₀ ⊗[A₀.RStage i₀] A₀.RStage j.1

/-- Helper for Lemma 10.127.11: the raw tensor transition map on descended tail stages. -/
noncomputable abbrev descendedTailRawMap
    (A₀ : DirectedLocalHomApproximation.{u, u, u} (RingHom.id R))
    (i₀ : A₀.Λ) (P₀ : Type u) [CommRing P₀] [Algebra (A₀.RStage i₀) P₀]
    (j k : Set.Ici i₀) (hjk : j ≤ k) :
    descendedTailRawStage A₀ i₀ P₀ j →+* descendedTailRawStage A₀ i₀ P₀ k :=
  letI : Algebra (A₀.RStage i₀) (A₀.RStage j.1) := (A₀.map i₀ j.1 j.2).toAlgebra
  letI : Algebra (A₀.RStage i₀) (A₀.RStage k.1) := (A₀.map i₀ k.1 k.2).toAlgebra
  (Algebra.TensorProduct.map (AlgHom.id P₀ P₀)
    { toRingHom := A₀.map j.1 k.1 hjk
      commutes' := fun x ↦
        DirectedSystem.map_map (f := fun i j h ↦ A₀.map i j h) j.2 hjk x } :
    _ →+* _)

end SameUniverse
