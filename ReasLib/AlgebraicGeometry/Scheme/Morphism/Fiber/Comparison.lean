/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.FlatCompatibility
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Operations
public import ReasLib.Topology.Specialization.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily

/-!
# Fibre comparison maps for families of cycles

This file records the scheme-theoretic fibre identifications used to move
cycles between a base change, an open restriction, and a fibre of a morphism
over `S`, together with the fibrewise morphism instances those operations need.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The spectrum map of a residue-field homomorphism is flat. -/
instance instFlat_residueFieldSpecMap {S S' : Scheme.{u}} (g : S' ⟶ S) (s' : S') :
    Flat (Spec.map (g.residueFieldMap s')) :=
  (Flat.SpecMap_iff (f := g.residueFieldMap s')).2
    (RingHom.Flat.of_isField (Field.toIsField _) (g.residueFieldMap s').hom)

/-- The identification `X'_{s'} ≅ X_{g(s')} ×_{Spec κ(g(s'))} Spec κ(s')` of
scheme-theoretic fibres induced by a cartesian square. -/
noncomputable def fiberBaseChangeIso {S X S' X' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (g' : X' ⟶ X) (f' : X' ⟶ S')
    (hpb : IsPullback g' f' f g) (s' : S') :
    pullback (f.fiberToSpecResidueField (g s')) (Spec.map (g.residueFieldMap s')) ≅
      f'.fiber s' :=
  (isPullback_fiberToSpecResidueField_of_isPullback hpb s').isoPullback.symm

/-- The open of the scheme-theoretic fibre `X_s` cut out by an open `U ⊆ X`. -/
def fiberOpen {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) (s : S) :
    (f.fiber s).Opens :=
  f.fiberι s ⁻¹ᵁ U

/-- The commutative square of a restriction `f.resLE V U`. -/
theorem commSq_resLE {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens) (V : S.Opens)
    (hU : U ≤ f ⁻¹ᵁ V) : CommSq U.ι (f.resLE V U hU) f V.ι :=
  ⟨(resLE_comp_ι f hU).symm⟩

/-- The comparison morphism from the fibre of a restriction to the original
fibre. -/
noncomputable abbrev resLEFiberMap {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)
    (V : S.Opens) (hU : U ≤ f ⁻¹ᵁ V) (s : V.toScheme) :
    (f.resLE V U hU).fiber s ⟶ f.fiber (V.ι s) :=
  fiberMap (f.resLE V U hU) U.ι V.ι f (commSq_resLE f U V hU) s

/-- The image of `resLEFiberMap` is contained in the open of the fibre cut out
by `U`. -/
theorem resLEFiberMap_range_subset_fiberOpen {X S : Scheme.{u}} (f : X ⟶ S)
    (U : X.Opens) (V : S.Opens) (hU : U ≤ f ⁻¹ᵁ V) (s : V.toScheme) :
    Set.range (resLEFiberMap f U V hU s) ⊆ Set.range (fiberOpen f U (V.ι s)).ι := by
  have hι : resLEFiberMap f U V hU s ≫ f.fiberι (V.ι s) =
      (f.resLE V U hU).fiberι s ≫ U.ι := by
    dsimp only [resLEFiberMap, fiberMap, Scheme.Hom.fiberι, pullback.map]
    exact pullback.lift_fst _ _ _
  rintro _ ⟨x, rfl⟩
  refine ⟨⟨resLEFiberMap f U V hU s x, ?_⟩, rfl⟩
  change f.fiberι (V.ι s) (resLEFiberMap f U V hU s x) ∈ U
  rw [← Scheme.Hom.comp_apply, hι, Scheme.Hom.comp_apply]
  exact ((f.resLE V U hU).fiberι s x).property

/-- The forward lift from a restriction fibre to the open cut out by `U` in
the original fibre. -/
noncomputable def resLEFiberHom {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)
    (V : S.Opens) (hU : U ≤ f ⁻¹ᵁ V) (s : V.toScheme) :
    (f.resLE V U hU).fiber s ⟶ (fiberOpen f U (V.ι s)).toScheme :=
  IsOpenImmersion.lift (fiberOpen f U (V.ι s)).ι (resLEFiberMap f U V hU s)
    (resLEFiberMap_range_subset_fiberOpen f U V hU s)

/-- The inverse lift from the open cut out by `U` in the original fibre to
the restriction fibre. -/
noncomputable def resLEFiberInv {X S : Scheme.{u}} (f : X ⟶ S) (U : X.Opens)
    (V : S.Opens) (hU : U ≤ f ⁻¹ᵁ V) (s : V.toScheme) :
    (fiberOpen f U (V.ι s)).toScheme ⟶ (f.resLE V U hU).fiber s := by
  let W := fiberOpen f U (V.ι s)
  let m := Spec.map (V.ι.residueFieldMap s)
  letI : IsIso m := by
    dsimp only [m]
    infer_instance
  have hW : W ≤ f.fiberι (V.ι s) ⁻¹ᵁ U := by
    exact le_rfl
  let p₁ := (f.fiberι (V.ι s)).resLE U W hW
  let p₂ := W.ι ≫ f.fiberToSpecResidueField (V.ι s) ≫ inv m
  refine pullback.lift p₁ p₂ ?_
  apply (cancel_mono V.ι).1
  calc
    (p₁ ≫ f.resLE V U hU) ≫ V.ι = W.ι ≫ f.fiberι (V.ι s) ≫ f := by
      simp only [p₁, Category.assoc, Scheme.Hom.resLE_comp_ι,
        Scheme.Hom.resLE_comp_ι_assoc]
    _ = W.ι ≫ f.fiberToSpecResidueField (V.ι s) ≫ S.fromSpecResidueField (V.ι s) := by
      rw [f.fiber_fac (V.ι s)]
    _ = (p₂ ≫ V.toScheme.fromSpecResidueField s) ≫ V.ι := by
      have hm : m ≫ S.fromSpecResidueField (V.ι s) = V.toScheme.fromSpecResidueField s ≫ V.ι :=
        V.ι.SpecMap_residueFieldMap_fromSpecResidueField s
      simp only [p₂, Category.assoc, ← hm, IsIso.inv_hom_id_assoc]

end AlgebraicGeometry.Scheme.Hom
