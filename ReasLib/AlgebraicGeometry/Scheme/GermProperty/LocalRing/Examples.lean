/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GermProperty.LocalRing
public import ReasLib.RingTheory.Etale.LocalProperty.Examples
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# Étale-local stalk properties

Noetherianity, dimension, regularity, discrete valuation, reducedness, normality,
Noetherian depth, Noetherian Cohen–Macaulayness, and Gorensteinness give étale-local
properties of scheme germs.
-/

@[expose] public section

universe u

open scoped ENat

namespace AlgebraicGeometry

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Ring equivalences identify regular sequences in the two maximal ideals. -/
private theorem moduleDepth_self_eq_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    moduleDepth R R = moduleDepth S S := by
  classical
  have hdepth (T : Type u) [CommRing T] [IsLocalRing T] :
      moduleDepth T T = sSup ((IsLocalRing.maximalIdeal T).regularSequenceLengths T) := by
    unfold moduleDepth Ideal.regularSequenceDepth
    rw [ite_eq_right]
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using
      (IsLocalRing.maximalIdeal.isMaximal T).ne_top
  rw [hdepth R, hdepth S]
  congr 1
  have hmap {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
      (f : A ≃+* B) (n : ℕ∞)
      (hn : n ∈ (IsLocalRing.maximalIdeal A).regularSequenceLengths A) :
      n ∈ (IsLocalRing.maximalIdeal B).regularSequenceLengths B := by
    obtain ⟨rs, hrs, hmem, hlen⟩ := hn
    refine ⟨rs.map f, ?_, ?_, ?_⟩
    · simpa using (f.toSemilinearEquiv.isRegular_congr' rs).mp hrs
    · apply Ideal.span_le.mpr
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      exact (IsLocalRing.mem_maximalIdeal (f a)).mpr
        ((map_mem_nonunits_iff f a).mpr
          ((IsLocalRing.mem_maximalIdeal a).mp (hmem (Ideal.subset_span ha))))
    · simpa using hlen
  ext n
  exact ⟨hmap e n, hmap e.symm n⟩

open CategoryTheory in
/-- Restriction along a ring equivalence reflects the vanishing of Ext groups. -/
private theorem isGorensteinLocalRing_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) [h : IsGorensteinLocalRing R] :
    IsGorensteinLocalRing S := by
  let F := ModuleCat.restrictScalars e.toRingHom
  letI : HasExt.{u} (ModuleCat.{u} R) := hasExt_of_enoughInjectives _
  letI : HasExt.{u} (ModuleCat.{u} S) := hasExt_of_enoughInjectives _
  refine ⟨isNoetherianRing_of_ringEquiv R e, ?_⟩
  obtain ⟨n, hn⟩ := (injectiveDimension_ne_top_iff (ModuleCat.of R R)).mp
    h.finiteSelfInjectiveDimension
  letI := hn
  haveI : HasInjectiveDimensionLE (F.obj (ModuleCat.of S S)) n :=
    hasInjectiveDimensionLT_of_iso (ModuleCat.restrictScalarsIsoOfEquiv e).symm (n + 1)
  refine (injectiveDimension_ne_top_iff (ModuleCat.of S S)).mpr ⟨n, ?_⟩
  apply HasInjectiveDimensionLT.mk
  intro i hi Y a
  apply (F.mapExt_bijective_of_preservesInjectiveObjects Y (ModuleCat.of S S) i).1
  simpa only [map_zero, CategoryTheory.Functor.mapExtAddHom_apply] using
    (Abelian.Ext.eq_zero_of_hasInjectiveDimensionLT (a.mapExactFunctor F) (n + 1) hi)

end AlgebraicGeometry
