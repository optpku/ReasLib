/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.AlgebraicGeometry.GroupoidScheme
public import ReasLib.AlgebraicGeometry.Scheme.Over.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Stabilizer

/-!
# The stabilizer diagram of a groupoid scheme

This module constructs the canonical diagram comparing pairs of arrows in a groupoid scheme
with the fibres of its stabilizer.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

-- The diagram uses definitionally equal slice and pullback objects in its morphism types.
set_option backward.isDefEq.respectTransparency false

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The source fibre `R ×_{s, U} U` of a groupoid scheme. -/
def sourceFiber {S : Scheme.{u}} (G : GroupoidScheme S) : Over S :=
  pullback G.s (𝟙 G.U)

/-- The self-pullback of the relation morphism of a groupoid scheme. -/
def relationSelfPullback {S : Scheme.{u}} (G : GroupoidScheme S) : Over S :=
  pullback G.toPreRelation.hom G.toPreRelation.hom

/-- The identity on the arrow scheme and the source map agree over the object scheme. -/
theorem sourceUnitMap_condition {S : Scheme.{u}} (G : GroupoidScheme S) :
    (𝟙 G.R) ≫ G.s = G.s ≫ 𝟙 G.U := by simp

/-- The canonical map `f ↦ (f, s(f))` into the source fibre. -/
def sourceUnitMap {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.R ⟶ G.sourceFiber :=
  pullback.lift (𝟙 G.R) G.s G.sourceUnitMap_condition

/-- The first projection from the source fibre to the arrow scheme. -/
def sourceUnitInverse {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.sourceFiber ⟶ G.R :=
  pullback.fst G.s (𝟙 G.U)

/-- The first projection of the source-unit map is the identity. -/
theorem sourceUnitMap_fst {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.sourceUnitMap ≫ G.sourceUnitInverse = 𝟙 G.R :=
  pullback.lift_fst _ _ _

/-- The second projection of the source-unit map is the source map. -/
theorem sourceUnitMap_snd {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.sourceUnitMap ≫ pullback.snd G.s (𝟙 G.U) = G.s :=
  pullback.lift_snd _ _ _

/-- The first projection followed by the source-unit map is the identity. -/
theorem sourceUnitInverse_sourceUnitMap {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.sourceUnitInverse ≫ G.sourceUnitMap = 𝟙 G.sourceFiber := by
  dsimp only [sourceFiber, sourceUnitInverse, sourceUnitMap]
  apply pullback.hom_ext
  · simp [Category.assoc]
  · simpa [Category.assoc, pullback.lift_snd] using
      (pullback.condition (f := G.s) (g := 𝟙 G.U))

/-- The projection from the source fibre to the object scheme. -/
def sourceProjection {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.sourceFiber ⟶ G.U :=
  pullback.snd G.s (𝟙 G.U)

private theorem diagram_relation_fst {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.toPreRelation.hom ≫ prod.fst = G.t :=
  prod.lift_fst _ _

private theorem diagram_relation_snd {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.toPreRelation.hom ≫ prod.snd = G.s :=
  prod.lift_snd _ _

private theorem relationPair_source {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback.fst G.toPreRelation.hom G.toPreRelation.hom ≫ G.s =
      pullback.snd G.toPreRelation.hom G.toPreRelation.hom ≫ G.s := by
  have h := congrArg (fun k => k ≫ prod.snd)
    (pullback.condition (f := G.toPreRelation.hom) (g := G.toPreRelation.hom))
  simpa only [Category.assoc, diagram_relation_snd G] using h

private theorem relationPair_target {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback.fst G.toPreRelation.hom G.toPreRelation.hom ≫ G.t =
      pullback.snd G.toPreRelation.hom G.toPreRelation.hom ≫ G.t := by
  have h := congrArg (fun k => k ≫ prod.fst)
    (pullback.condition (f := G.toPreRelation.hom) (g := G.toPreRelation.hom))
  simpa only [Category.assoc, diagram_relation_fst G] using h

/-- The inverse of the first arrow and the second arrow in a relation pair are composable. -/
theorem differenceArrow_condition {S : Scheme.{u}} (G : GroupoidScheme S) :
    (pullback.fst G.toPreRelation.hom G.toPreRelation.hom ≫ G.i) ≫ G.s =
      pullback.snd G.toPreRelation.hom G.toPreRelation.hom ≫ G.t := by
  calc
    _ = pullback.fst G.toPreRelation.hom G.toPreRelation.hom ≫ (G.i ≫ G.s) :=
      Category.assoc _ _ _
    _ = pullback.fst G.toPreRelation.hom G.toPreRelation.hom ≫ G.t :=
      congrArg (fun k => pullback.fst G.toPreRelation.hom G.toPreRelation.hom ≫ k)
        G.inverse_source
    _ = _ := relationPair_target G

/-- The loop `f⁻¹ ∘ g` associated to two arrows with equal source and target. -/
def differenceArrow {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.relationSelfPullback ⟶ G.R :=
  pullback.lift
      (pullback.fst G.toPreRelation.hom G.toPreRelation.hom ≫ G.i)
      (pullback.snd G.toPreRelation.hom G.toPreRelation.hom)
      G.differenceArrow_condition ≫ G.c

/-- The difference loop has relation map equal to the diagonal of its base point. -/
theorem differenceToStabilizer_condition {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.differenceArrow ≫ G.toPreRelation.hom =
      (pullback.snd G.toPreRelation.hom G.toPreRelation.hom ≫ G.s) ≫
        diag G.U := by
  apply prod.hom_ext
  · simp only [Category.assoc, diagram_relation_fst G, prod.lift_fst, Category.comp_id]
    dsimp only [differenceArrow, relationSelfPullback]
    simpa only [Category.assoc, G.comp_target, G.inverse_target,
      pullback.lift_fst_assoc] using relationPair_source G
  · simp only [Category.assoc, diagram_relation_snd G, prod.lift_snd, Category.comp_id]
    dsimp only [differenceArrow, relationSelfPullback]
    simp only [Category.assoc, G.comp_source, pullback.lift_snd_assoc]

@[reassoc]
private theorem diagram_comp_lift {S : Scheme.{u}} {W X Y Z V : Over S}
    {f : X ⟶ Z} {g : Y ⟶ Z} (k : V ⟶ W) (a : W ⟶ X) (b : W ⟶ Y)
    (h : a ≫ f = b ≫ g) :
    k ≫ pullback.lift a b h =
      pullback.lift (k ≫ a) (k ≫ b) (by simp only [Category.assoc, h]) := by
  apply pullback.hom_ext
  · simp [Category.assoc]
  · simp [Category.assoc]

private theorem diagram_compose_congr {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over S} {a a' b b' : T ⟶ G.R}
    (h : a ≫ G.s = b ≫ G.t) (h' : a' ≫ G.s = b' ≫ G.t)
    (ha : a = a') (hb : b = b') : G.compose a b h = G.compose a' b' h' := by
  subst a'
  subst b'
  rfl

private theorem diagram_inv_comp_cancel {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over S} (a b : T ⟶ G.R) (h : a ≫ G.s = b ≫ G.t)
    (h' : (a ≫ G.i) ≫ G.s = G.compose a b h ≫ G.t) :
    G.compose (a ≫ G.i) (G.compose a b h) h' = b := by
  have hi : (a ≫ G.i) ≫ G.s = a ≫ G.t := by
    simp [Category.assoc, G.inverse_source]
  have hib : G.compose (a ≫ G.i) a hi ≫ G.s = b ≫ G.t := by
    simpa [compose, Category.assoc, G.comp_source, pullback.lift_snd_assoc] using h
  have heq : G.compose (a ≫ G.i) a hi = (b ≫ G.t) ≫ G.e :=
    (G.comp_inverse a hi).trans (congrArg (fun k => k ≫ G.e) h)
  calc
    _ = G.compose (G.compose (a ≫ G.i) a hi) b hib :=
      (G.associativity (a ≫ G.i) a b hi h hib h').symm
    _ = G.compose ((b ≫ G.t) ≫ G.e) b
        (by simp [Category.assoc, G.identity_source]) :=
      diagram_compose_congr G _ _ heq rfl
    _ = b := G.left_identity b _

private theorem diagram_comp_inv_cancel {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over S} (a b : T ⟶ G.R) (h : (a ≫ G.i) ≫ G.s = b ≫ G.t)
    (h' : a ≫ G.s = G.compose (a ≫ G.i) b h ≫ G.t) :
    G.compose a (G.compose (a ≫ G.i) b h) h' = b := by
  have hi : a ≫ G.s = (a ≫ G.i) ≫ G.t := by
    simp [Category.assoc, G.inverse_target]
  have hab : G.compose a (a ≫ G.i) hi ≫ G.s = b ≫ G.t := by
    simpa [compose, Category.assoc, G.comp_source, pullback.lift_snd_assoc] using h
  have ht : a ≫ G.t = b ≫ G.t := by
    simpa [Category.assoc, G.inverse_source] using h
  have heq : G.compose a (a ≫ G.i) hi = (b ≫ G.t) ≫ G.e :=
    (G.inverse_comp a hi).trans (congrArg (fun k => k ≫ G.e) ht)
  calc
    _ = G.compose (G.compose a (a ≫ G.i) hi) b hab :=
      (G.associativity a (a ≫ G.i) b hi h hab h').symm
    _ = G.compose ((b ≫ G.t) ≫ G.e) b
        (by simp [Category.assoc, G.identity_source]) :=
      diagram_compose_congr G _ _ heq rfl
    _ = b := G.left_identity b _

private theorem diagonal_differenceArrow {S : Scheme.{u}} (G : GroupoidScheme S) :
    pullback.diagonal G.toPreRelation.hom ≫ G.differenceArrow = G.s ≫ G.e := by
  have hi : G.i ≫ G.s = (𝟙 G.R) ≫ G.t := by
    simpa using G.inverse_source
  have hp : pullback.diagonal G.toPreRelation.hom ≫
      pullback.lift
        (pullback.fst G.toPreRelation.hom G.toPreRelation.hom ≫ G.i)
        (pullback.snd G.toPreRelation.hom G.toPreRelation.hom)
        G.differenceArrow_condition = pullback.lift G.i (𝟙 G.R) hi := by
    apply pullback.hom_ext
    · simp [Category.assoc]
    · simp only [Category.assoc, pullback.lift_snd, pullback.diagonal_snd]
      rfl
  calc
    _ = (pullback.diagonal G.toPreRelation.hom ≫
        pullback.lift
          (pullback.fst G.toPreRelation.hom G.toPreRelation.hom ≫ G.i)
          (pullback.snd G.toPreRelation.hom G.toPreRelation.hom)
          G.differenceArrow_condition) ≫ G.c := (Category.assoc _ _ _).symm
    _ = pullback.lift G.i (𝟙 G.R) hi ≫ G.c := congrArg (fun k => k ≫ G.c) hp
    _ = G.s ≫ G.e := by simpa using G.comp_inverse (𝟙 G.R) (by simpa using hi)

/-- The source-unit map and its first-projection inverse form an isomorphism. -/
def sourceUnitIso {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.R ≅ G.sourceFiber where
  hom := G.sourceUnitMap
  inv := G.sourceUnitInverse
  hom_inv_id := G.sourceUnitMap_fst
  inv_hom_id := G.sourceUnitInverse_sourceUnitMap

/-- The forward morphism of the source-unit isomorphism is the source-unit map. -/
theorem sourceUnitIso_hom {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.sourceUnitIso.hom = G.sourceUnitMap := rfl

/-- The inverse morphism of the source-unit isomorphism is the first pullback projection. -/
theorem sourceUnitIso_inv {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.sourceUnitIso.inv = G.sourceUnitInverse := rfl

end AlgebraicGeometry.GroupoidScheme
