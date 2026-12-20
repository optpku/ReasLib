/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Instances
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Quotients of residue-identified Artinian local algebras

Ideals contained in the maximal ideal give quotient objects with canonical
projections and factor maps for morphisms that annihilate the ideal.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace ArtinianLocalAlgCat

/-- The quotient by an ideal contained in the maximal ideal is nontrivial. -/
theorem nontrivial_quotient (B : ArtinianLocalAlgCat Λ k) (J : Ideal B.carrier)
    (hJ : J ≤ maximalIdeal B.carrier) : Nontrivial (B.carrier ⧸ J) :=
  Ideal.Quotient.nontrivial_iff.mpr
    (mt (fun h ↦ eq_top_iff.2 (h.symm.trans_le hJ)) (Ideal.IsMaximal.ne_top inferInstance))

/-- The quotient by an ideal contained in the maximal ideal is local. -/
theorem isLocalRing_quotient (B : ArtinianLocalAlgCat Λ k) (J : Ideal B.carrier)
    (hJ : J ≤ maximalIdeal B.carrier) : IsLocalRing (B.carrier ⧸ J) :=
  @IsLocalRing.of_surjective' B.carrier (B.carrier ⧸ J) inferInstance inferInstance inferInstance
    (nontrivial_quotient B J hJ) (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective

/-- Every quotient of an Artinian local algebra is Artinian. -/
theorem isArtinianRing_quotient (B : ArtinianLocalAlgCat Λ k) (J : Ideal B.carrier) :
    IsArtinianRing (B.carrier ⧸ J) :=
  inferInstance

/-- The residue identification of a local algebra induces one on its proper quotients. -/
noncomputable def quotientResidueFieldIso (B : ArtinianLocalAlgCat Λ k)
    (J : Ideal B.carrier) (hJ : J ≤ maximalIdeal B.carrier)
    (hloc : IsLocalRing (B.carrier ⧸ J)) :
    @AlgEquiv Λ (@ResidueField (B.carrier ⧸ J) inferInstance hloc) k _ _ _
      (@ResidueField.algebra (B.carrier ⧸ J) inferInstance hloc Λ inferInstance inferInstance)
      inferInstance :=
  (Ideal.quotientEquivAlgOfEq Λ
      (@IsLocalRing.map_maximalIdeal_of_surjective B.carrier (B.carrier ⧸ J)
        inferInstance inferInstance inferInstance hloc
        (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective).symm).trans
    ((DoubleQuot.quotQuotEquivQuotOfLEₐ Λ hJ).trans B.residueFieldIso)

/-- Quotient an Artinian local algebra by an ideal contained in its maximal ideal. -/
noncomputable def quotient (B : ArtinianLocalAlgCat Λ k) (J : Ideal B.carrier)
    (hJ : J ≤ maximalIdeal B.carrier) : ArtinianLocalAlgCat Λ k :=
  ⟨CommRingCat.of (B.carrier ⧸ J), inferInstance,
    isLocalRing_quotient B J hJ, isArtinianRing_quotient B J,
    quotientResidueFieldIso B J hJ (isLocalRing_quotient B J hJ)⟩

/-- The carrier of the categorical quotient is the specified ideal quotient. -/
theorem quotient_carrier (B : ArtinianLocalAlgCat Λ k) (J : Ideal B.carrier)
    (hJ : J ≤ maximalIdeal B.carrier) :
    (B.quotient J hJ).carrier = (B.carrier ⧸ J) := rfl

/-- The categorical quotient is Artinian local with the induced residue identification. -/
theorem quotient_spec (B : ArtinianLocalAlgCat Λ k) (J : Ideal B.carrier)
    (hJ : J ≤ maximalIdeal B.carrier) :
    IsArtinianRing (B.quotient J hJ).carrier ∧ IsLocalRing (B.quotient J hJ).carrier ∧
      (B.quotient J hJ).residueFieldIso =
        quotientResidueFieldIso B J hJ (isLocalRing_quotient B J hJ) :=
  ⟨isArtinianRing_quotient B J, isLocalRing_quotient B J hJ, rfl⟩

/-- The canonical algebra quotient map is local. -/
theorem quotientMk_isLocalHom (B : ArtinianLocalAlgCat Λ k) (J : Ideal B.carrier)
    (hJ : J ≤ maximalIdeal B.carrier) :
    IsLocalHom (Ideal.Quotient.mkₐ Λ J : algebraHom B (B.quotient J hJ)) := by
  letI := nontrivial_quotient B J hJ
  haveI := IsLocalHom.of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  exact ⟨fun x hx ↦ isUnit_of_map_unit (Ideal.Quotient.mk J) x hx⟩

/-- The canonical quotient map respects the induced residue identification. -/
theorem quotientMk_residue_compat (B : ArtinianLocalAlgCat Λ k) (J : Ideal B.carrier)
    (hJ : J ≤ maximalIdeal B.carrier) :
    residueCompat (A := B) (B := B.quotient J hJ)
      (Ideal.Quotient.mkₐ Λ J) (quotientMk_isLocalHom B J hJ) = residueIsoHom B := by
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  rfl

end ArtinianLocalAlgCat
