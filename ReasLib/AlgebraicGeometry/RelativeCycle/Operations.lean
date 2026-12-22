/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily

/-!
# Restriction, flat pullback, and proper pushforward of fibre cycle families

This file defines the three family-level operations on fibre cycles: restriction
to a morphism of opens, flat pullback, and proper pushforward over a common
base.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function Set

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

variable {X S : Scheme.{u}}

/-- The comparison morphism from a restricted fibre of `φ : U ⟶ V` to the original fibre of `f`. -/
noncomputable def restrictFiberMap (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (φ : U.toScheme ⟶ V.toScheme) (hφ : φ ≫ V.ι = U.ι ≫ f) (t : V.toScheme) :
    φ.fiber t ⟶ f.fiber (V.ι t) :=
  Scheme.Hom.fiberMap φ U.ι V.ι f ⟨hφ.symm⟩ t

/-- Restricting a locally finite type morphism to opens in source and target preserves
local finite type. -/
theorem locallyOfFiniteType_restriction (f : X ⟶ S) [LocallyOfFiniteType f]
    (U : X.Opens) (V : S.Opens) (φ : U.toScheme ⟶ V.toScheme)
    (hφ : φ ≫ V.ι = U.ι ≫ f) : LocallyOfFiniteType φ := by
  haveI : LocallyOfFiniteType (φ ≫ V.ι) := hφ.symm ▸ inferInstance
  exact locallyOfFiniteType_of_comp φ V.ι

private theorem trdeg_le_of_ringHom_square
    {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Nontrivial R] [Nontrivial S] [Algebra R A] [Algebra S B]
    (f : R →+* S) (g : A →+* B) (hf : Function.Surjective f) (hg : Function.Injective g)
    (hc : (algebraMap S B).comp f = g.comp (algebraMap R A)) :
    Algebra.trdeg R A ≤ Algebra.trdeg S B := by
  rw [Algebra.trdeg]
  apply ciSup_le'
  intro s
  exact (s.property.ringHom_of_comp_eq f g hf hg hc).cardinalMk_le_trdeg

private theorem trdeg_eq_of_ringEquiv_square
    {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Nontrivial R] [Nontrivial S] [Algebra R A] [Algebra S B]
    (f : R ≃+* S) (g : A ≃+* B)
    (hc : (algebraMap S B).comp f.toRingHom = g.toRingHom.comp (algebraMap R A)) :
    Algebra.trdeg R A = Algebra.trdeg S B := by
  apply le_antisymm
  · exact trdeg_le_of_ringHom_square f.toRingHom g.toRingHom f.surjective g.injective hc
  · apply trdeg_le_of_ringHom_square f.symm.toRingHom g.symm.toRingHom f.symm.surjective g.symm.injective
    ext s
    apply g.injective
    simpa using (RingHom.congr_fun hc (f.symm s)).symm

private theorem residueField_trdeg_eq_of_openImmersions
    {X' Y' X Y : Scheme.{u}} (i : X' ⟶ X) [IsOpenImmersion i]
    (j : Y' ⟶ Y) [IsOpenImmersion j] (f : X ⟶ Y) (f' : X' ⟶ Y')
    (hc : i ≫ f = f' ≫ j) (x : X') :
    Algebra.trdeg (Y.residueField (f (i x))) (X.residueField (i x)) =
      Algebra.trdeg (Y'.residueField (f' x)) (X'.residueField x) := by
  let heq : f (i x) = j (f' x) := by
    simpa using congrArg (fun k : X' ⟶ Y ↦ k x) hc
  let b := (Y.residueFieldCongr heq).hom ≫ j.residueFieldMap (f' x)
  haveI : IsIso b := by
    dsimp only [b]
    infer_instance
  let eR := (asIso b).commRingCatIsoToRingEquiv
  let eA := (asIso (i.residueFieldMap x)).commRingCatIsoToRingEquiv
  apply trdeg_eq_of_ringEquiv_square eR eA
  have hmap := Scheme.Hom.residueFieldMap_congr hc x
  rw [Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp] at hmap
  exact congrArg CommRingCat.Hom.hom hmap.symm

/-- The comparison morphism from a fibre of `p ≫ f` to the corresponding fibre of `f`. -/
noncomputable def flatPullbackFiberMap {X' : Scheme.{u}} (f : X ⟶ S) (p : X' ⟶ X)
    (s : S) : (p ≫ f).fiber s ⟶ f.fiber s :=
  Scheme.Hom.fiberMap (p ≫ f) p (𝟙 S) f ⟨(Category.comp_id (p ≫ f)).symm⟩ s

/-- The comparison morphism from a fibre of `f` to the corresponding fibre of `pY`. -/
noncomputable def pushforwardFiberMap {Y : Scheme.{u}} (f : X ⟶ S)
    (pY : Y ⟶ S) (h : X ⟶ Y) (hc : h ≫ pY = f) (s : S) :
    f.fiber s ⟶ pY.fiber s :=
  Scheme.Hom.fiberMap f h (𝟙 S) pY ⟨hc.trans (Category.comp_id f).symm⟩ s

/-- The fibre morphism of a proper morphism over a common base is proper. -/
instance instIsProper_pushforwardFiberMap {Y : Scheme.{u}} (f : X ⟶ S)
    (pY : Y ⟶ S) (h : X ⟶ Y) [IsProper h] (hc : h ≫ pY = f) (s : S) :
    IsProper (pushforwardFiberMap f pY h hc s) := by
  let q := pullback.map f (S.fromSpecResidueField s) pY (S.fromSpecResidueField s)
    h (𝟙 _) (𝟙 S) (by simpa using hc.symm) (by simp)
  have hq : IsProper q := by
    dsimp only [q]
    rw [pullback_map_eq_pullbackFstFstIso_inv]
    infer_instance
  have heq : pushforwardFiberMap f pY h hc s = q := by
    apply pullback.hom_ext
    · simp [pushforwardFiberMap, Scheme.Hom.fiberMap, q]
    · simp [pushforwardFiberMap, Scheme.Hom.fiberMap, q]
  exact heq.symm ▸ hq

end AlgebraicGeometry.RelativeCycle
