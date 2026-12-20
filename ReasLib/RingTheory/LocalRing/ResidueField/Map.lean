/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Maps and equivalences of residue fields

This file records the functoriality of residue-field maps and turns the
bijectivity of a residue-field map induced by a map surjective on stalks into
an algebra equivalence.  It also gives map-level properties of the residue map
of a local homomorphism without registering a competing residue-field algebra
instance.
-/

namespace Ideal.ResidueField

universe u v w

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

/-- The algebra structure on `κ(P)` over `κ(p)` induced by `P.LiesOver p` via the
canonical localized lying-over algebra. -/
@[stacks 04GW "residue-field algebra induced by lying over", implicit_reducible]
noncomputable def algebraOfLiesOver (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime]
    [P.LiesOver p] : Algebra p.ResidueField P.ResidueField :=
  -- Local instance justification (instance diamond): Mathlib deliberately keeps the localized
  -- lying-over algebra explicit because a global instance creates competing localization paths.
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime P) :=
    Localization.AtPrime.algebraOfLiesOver p P
  -- Local instance justification (proof-local temporary data): this records that the selected
  -- localized algebra is the canonical lying-over map used by the residue-field construction.
  letI : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime P) := inferInstance
  IsLocalRing.ResidueField.instAlgebra

/-- The algebra map of `algebraOfLiesOver` is the canonical map on ideal residue fields. -/
@[simp, stacks 04GW "algebra map of the lying-over residue-field algebra"]
theorem algebraMap_algebraOfLiesOver
    (p : Ideal R) [p.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver p] :
    -- Local instance justification (instance diamond): keep the branch-dependent residue algebra
    -- scoped to this statement instead of registering a competing global instance.
    letI : Algebra p.ResidueField P.ResidueField := algebraOfLiesOver p P
    algebraMap p.ResidueField P.ResidueField =
      Ideal.ResidueField.map p P (algebraMap R S) (Ideal.LiesOver.over) := by
  rfl

/-- The residue-field map of an algebra map surjective on stalks is an algebra
equivalence at corresponding prime ideals. -/
@[stacks 04GW "residue-field algebra equivalence from stalk surjectivity"]
noncomputable def mapAlgEquivOfSurjectiveOnStalks
    {K : Type u} {A : Type v} {B : Type w} [CommRing K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (I : Ideal A) [I.IsPrime] (J : Ideal B) [J.IsPrime]
    (hcomap : I = Ideal.comap f J) (hf : f.toRingHom.SurjectiveOnStalks) :
    I.ResidueField ≃ₐ[K] J.ResidueField :=
  AlgEquiv.ofBijective (Ideal.ResidueField.mapₐ I J f hcomap)
    (hf.residueFieldMap_bijective I J hcomap)

/-- For compatible ambient scalar towers, the canonical residue-field map at a lying-over
pair is the ambient `κ(p)`-algebra map. -/
@[stacks 04GW "lying-over residue-field map as an algebra map"]
theorem map_eq_algebraMap_of_liesOver
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra p.ResidueField q.ResidueField]
    [IsScalarTower R S q.ResidueField] [IsScalarTower R p.ResidueField q.ResidueField] :
    Ideal.ResidueField.map p q (algebraMap R S) (Ideal.over_def q p) =
      algebraMap p.ResidueField q.ResidueField := by
  apply Ideal.ResidueField.ringHom_ext
  ext r
  simp only [RingHom.comp_apply]
  rw [Ideal.ResidueField.map_algebraMap]
  rw [← IsScalarTower.algebraMap_apply R S q.ResidueField]
  rw [← IsScalarTower.algebraMap_apply R p.ResidueField q.ResidueField]

/-- The residue-field algebra equivalence induced by stalk-surjectivity in a compatible ambient
scalar tower. -/
@[stacks 04GW "lying-over residue-field algebra equivalence"]
noncomputable def algEquivOfStalks
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra p.ResidueField q.ResidueField]
    [IsScalarTower R S q.ResidueField] [IsScalarTower R p.ResidueField q.ResidueField]
    (hf : (algebraMap R S).SurjectiveOnStalks) :
    p.ResidueField ≃ₐ[p.ResidueField] q.ResidueField :=
  AlgEquiv.ofRingEquiv
    (f := (mapAlgEquivOfSurjectiveOnStalks (Algebra.ofId R S) p q
      (Ideal.over_def q p) hf).toRingEquiv)
    fun x => by
      change Ideal.ResidueField.map p q (algebraMap R S) (Ideal.over_def q p) x =
        algebraMap p.ResidueField q.ResidueField x
      rw [map_eq_algebraMap_of_liesOver p q]

/-- The `κ(p)`-algebra equivalence at a lying-over pair induced by a map
surjective on stalks. -/
@[stacks 04GW "lying-over residue-field equivalence specialization"]
noncomputable def algEquivOfSurjectiveOnStalks
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    (hf : (algebraMap R S).SurjectiveOnStalks) :
    -- Local instance justification (noncanonical choice): the residue-field algebra depends on
    -- the selected lying-over prime.
    letI : Algebra p.ResidueField q.ResidueField := algebraOfLiesOver p q
    p.ResidueField ≃ₐ[p.ResidueField] q.ResidueField :=
  -- Local instance justification (noncanonical choice): construct the equivalence using the
  -- algebra attached to this lying-over pair.
  letI : Algebra p.ResidueField q.ResidueField := algebraOfLiesOver p q
  AlgEquiv.ofRingEquiv
    (f := (mapAlgEquivOfSurjectiveOnStalks (Algebra.ofId R S) p q
      (Ideal.over_def q p) hf).toRingEquiv)
    fun x => by
      change Ideal.ResidueField.map p q (algebraMap R S) (Ideal.over_def q p) x =
        algebraMap p.ResidueField q.ResidueField x
      rw [← algebraMap_algebraOfLiesOver p q]

end Ideal.ResidueField

namespace Ideal

universe u v

end Ideal

namespace RingHom.ResidueField

universe u v

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

/-- The predicate that the residue-field map induced by a local ring
homomorphism is finite and purely inseparable. -/
noncomputable def FinitePurelyInseparable
    (f : R →+* S) (hlocal : IsLocalHom f) : Prop :=
  let fκ : IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField S :=
    @IsLocalRing.ResidueField.map R S _ _ _ _ f hlocal
  fκ.Finite ∧ fκ.IsPurelyInseparable

end RingHom.ResidueField

namespace AlgEquiv

universe u v

open IsLocalRing
open scoped TensorProduct

end AlgEquiv

namespace AlgHom

universe u v

end AlgHom
