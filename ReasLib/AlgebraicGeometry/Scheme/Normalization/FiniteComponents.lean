/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Normal.Components
public import ReasLib.AlgebraicGeometry.Scheme.GenericPoints.Coproduct.FiniteComponents
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.CompactOpens
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.Normalization.Reduction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Normalization and finite irreducible components

This file records decomposition, generic-point behavior, factorization, and lifting results for
relative and absolute normalizations under finite irreducible-component hypotheses.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

private theorem isNormalRing_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsNormalRing R] (e : R ≃+* S) : IsNormalRing S := by
  have hloc (p : PrimeSpectrum S) :
      IsDomain (Localization.AtPrime p.asIdeal) ∧
        IsIntegrallyClosed (Localization.AtPrime p.asIdeal) := by
    let q : Ideal R := p.asIdeal.comap e.toRingHom
    haveI : q.IsPrime := inferInstance
    let h : Localization.AtPrime q ≃+* Localization.AtPrime p.asIdeal :=
      IsLocalization.ringEquivOfRingEquiv (M := q.primeCompl)
        (T := p.asIdeal.primeCompl) _ _ e (e.map_primeCompl_comap_eq p.asIdeal)
    exact ⟨h.symm.injective.isDomain h.symm.toRingHom, IsIntegrallyClosed.of_equiv h⟩
  exact ⟨fun p ↦ (hloc p).1, fun p ↦ (hloc p).2⟩

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

namespace Normalization

private theorem genericPointSpectrumCoproduct_isLocallyNoetherian (X : Scheme.{u}) :
    IsLocallyNoetherian (genericPointSpectrumCoproduct X) := by
  exact (isLocallyNoetherian_iff_openCover
    (sigmaOpenCover (fun η : genericPoints X ↦ Spec (X.residueField η.1)))).mpr
    (fun i ↦ by change IsLocallyNoetherian (Spec (X.residueField i.1)); infer_instance)

private theorem genericPointSpectrumCoproduct_isNormal (X : Scheme.{u}) :
    (genericPointSpectrumCoproduct X).isNormal := by
  intro x
  obtain ⟨⟨i, y⟩, rfl⟩ :=
    (sigmaMk (fun η : genericPoints X ↦ Spec (X.residueField η.1))).surjective x
  simp only [sigmaMk_mk]
  change IsNormalRing ((genericPointSpectrumCoproduct X).presheaf.stalk
    (Limits.Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) i y))
  have hy : y ∈ genericPoints (Spec (X.residueField i.1)) := by
    rw [genericPoints_eq_singleton (α := Spec (X.residueField i.1))]
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  haveI : _root_.IsReduced (X.residueField i.1) := isReduced_of_noZeroDivisors
  have hf : IsField ((Spec (X.residueField i.1)).presheaf.stalk y) :=
    isField_stalk_of_closure_mem_irreducibleComponents _ y hy
  haveI : IsOpenImmersion
      (Limits.Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) i) := by
    change IsOpenImmersion
      ((sigmaOpenCover (fun η : genericPoints X ↦ Spec (X.residueField η.1))).f i)
    exact (sigmaOpenCover (fun η : genericPoints X ↦ Spec (X.residueField η.1))).map_prop i
  have hg : IsField ((genericPointSpectrumCoproduct X).presheaf.stalk
      (Limits.Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) i y)) :=
    (asIso
      ((Limits.Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) i).stalkMap y)).commRingCatIsoToRingEquiv.isField hf
  letI := hg.toField
  infer_instance

private theorem genericPointSpectrumCoproductTo_bijOn (X : Scheme.{u}) :
    Set.BijOn (genericPointSpectrumCoproductTo X)
      (genericPoints (genericPointSpectrumCoproduct X)) (genericPoints X) := by
  have hpoints : genericPoints (genericPointSpectrumCoproduct X) = Set.univ := by
    letI : DiscreteTopology (genericPointSpectrumCoproduct X) :=
      (sigmaMk (fun η : genericPoints X ↦ Spec (X.residueField η.1))).discreteTopology
    apply Set.eq_univ_of_forall
    intro x
    change closure {x} ∈ irreducibleComponents (genericPointSpectrumCoproduct X)
    rw [isClosed_singleton.closure_eq]
    refine ⟨isIrreducible_singleton, ?_⟩
    intro S hS hxS y hy
    exact Set.mem_singleton_iff.mpr (hS.2.subsingleton hy (hxS (Set.mem_singleton x)))
  have happly (η : genericPoints X) (p : Spec (X.residueField η.1)) :
      genericPointSpectrumCoproductTo X
        (Limits.Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) η p) = η.1 := by
    change (Limits.Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) η ≫
      genericPointSpectrumCoproductTo X) p = η.1
    rw [genericPointSpectrumCoproductTo_ι]
    exact X.fromSpecResidueField_apply η.1 p
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨i, a⟩, rfl⟩ :=
      (sigmaMk (fun η : genericPoints X ↦ Spec (X.residueField η.1))).surjective a
    simpa only [sigmaMk_mk, happly] using i.2
  · intro a ha b hb hab
    obtain ⟨⟨i, a⟩, rfl⟩ :=
      (sigmaMk (fun η : genericPoints X ↦ Spec (X.residueField η.1))).surjective a
    obtain ⟨⟨j, b⟩, rfl⟩ :=
      (sigmaMk (fun η : genericPoints X ↦ Spec (X.residueField η.1))).surjective b
    have hij : i = j := Subtype.ext (by
      simpa only [sigmaMk_mk, happly] using hab)
    subst j
    congr 1
    exact congrArg (fun p ↦ Sigma.mk i p) (Subsingleton.elim a b)
  · intro x hx
    let η : genericPoints X := ⟨x, hx⟩
    let p : Spec (X.residueField x) := IsLocalRing.closedPoint (X.residueField x)
    refine ⟨Limits.Sigma.ι (fun η : genericPoints X ↦ Spec (X.residueField η.1)) η p,
      ?_, happly η p⟩
    rw [hpoints]
    trivial

end Normalization

end AlgebraicGeometry.Scheme
