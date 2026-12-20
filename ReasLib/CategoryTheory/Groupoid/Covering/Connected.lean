/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Equivalence
public import ReasLib.CategoryTheory.Groupoid.Covering.Lifting
public import ReasLib.CategoryTheory.Functor.VertexGroup
public import ReasLib.CategoryTheory.Functor.GroupoidAction.Transitivity
public import ReasLib.CategoryTheory.CategoryOfElements.Section

/-!
# Connected coverings of groupoids

`CategoryTheory.GroupoidOver B` is the slice of groupoids over `B`, with
morphisms given by strictly commuting triangles. `CategoryTheory.ConnectedCovering B`
is the full subcategory of covering functors with connected total groupoid.

For connected `B`, the category of elements defines a fully faithful functor
from transitive set-valued actions of `B` to connected coverings. Each fiber of
the elements projection identifies with the corresponding set of the action,
and translation along an arrow agrees with the action of that arrow.

A map from a connected source over `B` to a covering, with prescribed source
and target points over the same base object, exists uniquely exactly when the
source vertex-group image lies in the target image. For connected coverings,
such a map is an isomorphism exactly when these subgroups are equal.
-/

public section

universe u v w

namespace CategoryTheory

variable {B : Type u} [Groupoid.{v} B]

namespace GroupoidOver

/-- Lift the objects of a groupoid while keeping its original arrows and composition. -/
abbrev liftedBase (B : Type u) [Groupoid.{v} B] : Grpd.{v, max u v} :=
  @Grpd.of (ULift.{v} B)
    { toCategory := uliftCategory B
      inv := fun f => Groupoid.inv f
      inv_comp := fun f => Groupoid.inv_comp f
      comp_inv := fun f => Groupoid.comp_inv f }

end GroupoidOver

/-- Groupoid functors over a fixed groupoid `B`, with total groupoids in
`Type (max u v)` and morphisms given by strictly commuting triangles. -/
abbrev GroupoidOver (B : Type u) [Groupoid.{v} B] : Type (max u v + 1) :=
  Over (GroupoidOver.liftedBase B)

namespace GroupoidOver

/-- The functor to the original base of an object in the lifted slice. -/
abbrev projection (X : GroupoidOver B) : X.left ⥤ B :=
  X.hom ⋙ ULift.downFunctor

/-- A functor to the original base defines an object of the lifted slice. -/
abbrev mk {E : Type (max u v)} [Groupoid.{v} E] (p : E ⥤ B) : GroupoidOver B :=
  Over.mk (Y := Grpd.of E) (p ⋙ ULift.upFunctor)

/-- The projection of the slice object defined by `p` is `p`. -/
@[simp] theorem projection_mk {E : Type (max u v)} [Groupoid.{v} E] (p : E ⥤ B) :
    (mk p).projection = p :=
  rfl

/-- The underlying functor of a slice morphism commutes with the projections to `B`. -/
theorem comm {X Y : GroupoidOver B} (f : X ⟶ Y) :
    f.left ⋙ Y.projection = X.projection :=
  congrArg (fun F : X.left ⥤ liftedBase B => F ⋙ ULift.downFunctor) (Over.w f)

/-- A functor strictly commuting with the projections to `B` defines a slice morphism. -/
abbrev homMk {X Y : GroupoidOver B} (F : X.left ⥤ Y.left)
    (hF : F ⋙ Y.projection = X.projection) : X ⟶ Y :=
  Over.homMk F (congrArg (fun G : X.left ⥤ B =>
    @Functor.comp X.left _ B _ (ULift.{v} B) (uliftCategory B) G ULift.upFunctor) hF)

/-- The underlying functor of a strict triangle constructed from `F` is `F`. -/
@[simp] theorem homMk_left {X Y : GroupoidOver B} (F : X.left ⥤ Y.left)
    (hF : F ⋙ Y.projection = X.projection) : (homMk F hF).left = F :=
  rfl

end GroupoidOver

/-- The category `Cov(B)` of connected covering functors over the groupoid `B`, realized as the
full subcategory of groupoid functors over `B` on covering functors with connected total
groupoid. -/
abbrev ConnectedCovering (B : Type u) [Groupoid.{v} B] : Type (max u v + 1) :=
  ObjectProperty.FullSubcategory
    (fun X : GroupoidOver B ↦ Functor.IsCovering X.projection ∧ IsConnected X.left)

namespace ConnectedCovering

/-- The underlying functor of an object of `Cov(B)` is a covering functor over `B`. -/
theorem isCovering (X : ConnectedCovering B) :
    Functor.IsCovering X.obj.projection :=
  X.2.1

/-- The total groupoid of an object of `Cov(B)` is connected. -/
theorem isConnected (X : ConnectedCovering B) :
    IsConnected X.obj.left :=
  X.2.2

end ConnectedCovering

/-- Passing to categories of elements turns a `B`-action into a groupoid functor over `B`. -/
abbrev elementsFunctorOver (T : B ⥤ Type v) : GroupoidOver B :=
  GroupoidOver.mk (Functor.Elements.π T)

/-- If every vertex-group action of `T` is transitive, then the projection from its category of
elements to `B` is a covering functor. -/
-- Proof sketch: transitivity makes every fiber nonempty, so the projection is surjective on
-- objects. Morphisms in the category of elements are determined uniquely by their image in `B`,
-- which yields the required bijection on stars.
theorem transitiveAction_elements_isCovering
    (T : B ⥤ Type v) (hT : Functor.IsTransitive T) :
    Functor.IsCovering (Functor.Elements.π T) := by
  refine ⟨?_, ?_⟩
  · intro b
    -- Use transitivity at `b` to choose a point in the fiber over `b`.
    rcases (@MulAction.isTransitive_iff_nonempty_pretransitive _ _ _
      (Functor.vertexGroupAction T b)).mp (hT b) with ⟨hb, _⟩
    obtain ⟨t⟩ := hb
    exact ⟨T.elementsMk b t, rfl⟩
  · intro e
    -- Normalize each star object to an `Under.mk` representative.
    let lift : Under e.obj → Under e := fun u ↦
      Under.mk (Functor.Elements.homOfMap e
        (T.elementsMk u.right (T.map u.hom e.val)) u.hom rfl)
    have hlift :
        ∀ u : Under e,
          lift ((Under.post (Functor.Elements.π T)).obj u) = u := by
      intro u
      obtain ⟨Y, f, rfl⟩ := Under.mk_surjective u
      let Y₀ := T.elementsMk Y.obj (T.map f.hom e.val)
      let m₀ : e ⟶ Y₀ := Functor.Elements.homOfMap e Y₀ f.hom rfl
      have hY : Y₀ = Y := by
        refine Functor.Elements.ext _ _ rfl ?_
        change T.map (𝟙 Y.obj) (T.map f.hom e.val) = Y.val
        simpa only [Functor.map_id, CategoryTheory.id_apply] using f.map_val
      have hm : m₀ ≫ eqToHom hY = f := by
        -- Compare the two morphisms only on their underlying arrows in `B`.
        apply Functor.Elements.Hom.ext
        have hmap : (Functor.Elements.π T).map (eqToHom hY) = 𝟙 Y.obj := by
          rw [eqToHom_map (Functor.Elements.π T), eqToHom_refl] <;> rfl
        change f.hom ≫ (eqToHom hY).hom = f.hom
        rw [show (eqToHom hY).hom = 𝟙 Y.obj from hmap, Category.comp_id]
      calc
        lift ((Under.post (Functor.Elements.π T)).obj (Under.mk f)) = Under.mk m₀ := by
          rfl
        _ = Under.mk (m₀ ≫ eqToHom hY) := by
          symm
          exact CategoryTheory.Functor.IsCovering.under_mk_comp_eqToHom m₀ hY
        _ = Under.mk f := by
          rw [hm]
    refine ⟨?_, ?_⟩
    · intro u₁ u₂ h
      -- The normalized lift is a left inverse to the star map, hence injectivity.
      rw [← hlift u₁, ← hlift u₂, h]
    · intro u
      -- On a literal `Under.mk` representative, the chosen lift maps back definitionally.
      refine ⟨lift u, ?_⟩
      obtain ⟨Y, f, rfl⟩ := Under.mk_surjective u
      rfl

section

variable [IsConnected B]

/-- For a connected base groupoid, the category of elements of a transitive `B`-action is
connected. -/
-- Proof sketch: choose an arrow in `B` joining the underlying base objects and then use
-- transitivity in the target fiber to connect the transported element to the chosen target point.
theorem transitiveAction_elements_isConnected
    (T : B ⥤ Type v) (hT : Functor.IsTransitive T) :
    IsConnected T.Elements := by
  classical
  let b₀ : B := Classical.choice inferInstance
  rcases (@MulAction.isTransitive_iff_nonempty_pretransitive _ _ _
    (Functor.vertexGroupAction T b₀)).mp (hT b₀) with ⟨hb₀, _⟩
  obtain ⟨t₀⟩ := hb₀
  let x₀ := T.elementsMk b₀ t₀
  refine CategoryTheory.IsConnected.of_induct (j₀ := x₀) ?_
  intro p hp₀ hstep y
  let f : b₀ ⟶ y.obj := Classical.choice
    (CategoryTheory.nonempty_hom_of_preconnected_groupoid b₀ y.obj)
  obtain ⟨_, hpre⟩ := (@MulAction.isTransitive_iff_nonempty_pretransitive _ _ _
    (Functor.vertexGroupMulAction T y.obj)).mp
    ((Functor.isTransitive_iff_forall_vertexGroupMulAction_isTransitive T).mp hT y.obj)
  obtain ⟨γ, hγ⟩ := @MulAction.IsPretransitive.exists_smul_eq _ _ _ hpre (T.map f t₀) y.val
  change T.map γ.asHom (T.map f t₀) = y.val at hγ
  -- The composite carries the chosen element to the target element.
  have hmor : x₀ ⟶ y := by
    refine Functor.Elements.homOfMap x₀ y (f ≫ γ.asHom) ?_
    change T.map (f ≫ γ.asHom) t₀ = y.val
    simpa only [Functor.map_comp, CategoryTheory.comp_apply] using hγ
  exact (hstep hmor).mp hp₀

/-- The category-of-elements bridge identifying transitive `B`-actions with connected covering
functors over `B`. -/
@[expose] def transitiveGroupoidActionToConnectedCovering :
    ObjectProperty.FullSubcategory
      (Functor.IsTransitive : ObjectProperty (B ⥤ Type v)) ⥤
        ConnectedCovering B where
  obj T :=
    ⟨elementsFunctorOver T.1,
      ⟨transitiveAction_elements_isCovering T.1 T.2,
        transitiveAction_elements_isConnected T.1 T.2⟩⟩
  map {T U} α := ObjectProperty.homMk <|
    GroupoidOver.homMk (NatTrans.mapElements α.1) (NatTrans.mapElements_comp_π α.1)
  map_id T := by
    apply ObjectProperty.hom_ext
    rfl
  map_comp α β := by
    apply ObjectProperty.hom_ext
    rfl

end

/-- An over-morphism between categories of elements determines a
natural transformation of the underlying functors. -/
-- The commutativity condition over `B` pins down the first component of each image object, so the
-- second component can be read off as the desired value of the natural transformation.
private theorem elementsFunctorOver_obj_fst_eq
    {T U : B ⥤ Type v} (F : elementsFunctorOver T ⟶ elementsFunctorOver U)
    (x : T.Elements) :
    ((F.left : T.Elements ⥤ U.Elements).obj x).obj = x.obj := by
  let G : T.Elements ⥤ U.Elements := F.left
  have hOver : G ⋙ Functor.Elements.π U = Functor.Elements.π T := GroupoidOver.comm F
  exact Functor.congr_obj hOver x

/-- An over-morphism of categories of elements preserves the base
object of every element, so its second component defines a natural transformation. -/
private noncomputable def elementsFunctorOver_natTrans_of_over_hom
    {T U : B ⥤ Type v} (F : elementsFunctorOver T ⟶ elementsFunctorOver U) :
    T ⟶ U where
  app x := TypeCat.ofHom fun t ↦
    let z := T.elementsMk x t
    let h := elementsFunctorOver_obj_fst_eq (F := F) z
    let G : T.Elements ⥤ U.Elements := F.left
    U.map (eqToHom h) (G.obj z).val
  naturality {x} {y} f := by
    apply ConcreteCategory.hom_ext
    intro t
    let G : T.Elements ⥤ U.Elements := F.left
    have hOver : G ⋙ Functor.Elements.π U = Functor.Elements.π T := GroupoidOver.comm F
    let xt := T.elementsMk x t
    let yt := T.elementsMk y (T.map f t)
    let m : xt ⟶ yt := Functor.Elements.homOfMap xt yt f rfl
    let hx := elementsFunctorOver_obj_fst_eq (F := F) xt
    let hy := elementsFunctorOver_obj_fst_eq (F := F) yt
    have hmap : U.map (G.map m).hom (G.obj xt).val = (G.obj yt).val :=
      (G.map m).map_val
    have hval : (G.map m).hom = eqToHom hx ≫ f ≫ eqToHom hy.symm :=
      Functor.congr_hom hOver m
    -- Transport the second components along the equalities supplied by the over condition.
    rw [hval, U.map_comp, U.map_comp] at hmap
    simp only [CategoryTheory.comp_apply] at hmap
    have hcancel (s : U.obj y) :
        U.map (eqToHom hy) (U.map (eqToHom hy.symm) s) = s := by
      rw [← CategoryTheory.comp_apply, ← U.map_comp]
      simp
    change U.map (eqToHom hy) (G.obj yt).val =
      U.map f (U.map (eqToHom hx) (G.obj xt).val)
    rw [← hmap, hcancel]

/-- Reconstructing an over-morphism from the recovered natural
transformation gives back the original over-morphism. -/
-- Compare the two functors on objects and then on morphisms; both comparisons reduce to the fact
-- that `F` already lies over `B`.
private theorem elementsFunctorOver_natTrans_of_over_hom_spec
    {T U : B ⥤ Type v} (F : elementsFunctorOver T ⟶ elementsFunctorOver U) :
    GroupoidOver.homMk
        (NatTrans.mapElements (elementsFunctorOver_natTrans_of_over_hom F))
        (NatTrans.mapElements_comp_π (elementsFunctorOver_natTrans_of_over_hom F)) = F := by
  apply Over.OverMorphism.ext
  let α := elementsFunctorOver_natTrans_of_over_hom F
  let G : T.Elements ⥤ U.Elements := F.left
  change α.mapElements = G
  have hOver : G ⋙ Functor.Elements.π U = Functor.Elements.π T := GroupoidOver.comm F
  have hObj (z : T.Elements) : α.mapElements.obj z = G.obj z := by
    let h := elementsFunctorOver_obj_fst_eq (F := F) z
    apply Functor.Elements.ext _ _ h.symm
    -- On each object, the reconstructed second component is exactly the original one.
    change U.map (eqToHom h.symm) (U.map (eqToHom h) (G.obj z).val) = (G.obj z).val
    rw [← CategoryTheory.comp_apply, ← U.map_comp]
    simp
  refine CategoryTheory.Functor.ext hObj ?_
  intro z₁ z₂ k
  apply Functor.Elements.Hom.ext
  -- Over morphisms in the category of elements are determined by their image in `B`.
  change (Functor.Elements.π T).map k =
    (Functor.Elements.π U).map (eqToHom (hObj z₁) ≫ G.map k ≫ eqToHom (hObj z₂).symm)
  rw [Functor.map_comp, Functor.map_comp,
    eqToHom_map (Functor.Elements.π U), eqToHom_map (Functor.Elements.π U)]
  exact (conj_eqToHom_iff_heq _ _
      (congrArg (Functor.Elements.π U).obj (hObj z₁))
      (congrArg (Functor.Elements.π U).obj (hObj z₂))).2
    ((Functor.hcongr_hom hOver k).symm)

/-- The category-of-elements construction is faithful on morphisms of
transitive actions. -/
-- Once an over-morphism is reconstructed uniquely from its category-of-elements image, equality of
-- those images forces equality of the original natural transformations objectwise.
private theorem elementsFunctorOver_hom_injective
    (T U : B ⥤ Type v) :
    Function.Injective
      (fun α : T ⟶ U ↦
        (GroupoidOver.homMk (NatTrans.mapElements α) (NatTrans.mapElements_comp_π α) :
          elementsFunctorOver T ⟶ elementsFunctorOver U)) := by
  intro α β hαβ
  ext x t
  have hobj : U.elementsMk x (α.app x t) = U.elementsMk x (β.app x t) := by
    exact congrArg (fun F : elementsFunctorOver T ⟶ elementsFunctorOver U =>
      (F.left : T.Elements ⥤ U.Elements).obj (T.elementsMk x t)) hαβ
  -- Equality at the same base object forces equality of the values.
  injection hobj

/-- Distinct natural transformations induce distinct morphisms of connected coverings. -/
instance transitiveGroupoidActionToConnectedCovering_faithful [IsConnected B] :
    (transitiveGroupoidActionToConnectedCovering (B := B)).Faithful where
  map_injective := by
    intro X Y f g h
    apply ObjectProperty.hom_ext
    exact elementsFunctorOver_hom_injective X.obj Y.obj (congrArg (fun k => k.hom) h)

/-- Every strict triangle between categories of elements comes from a natural transformation. -/
instance transitiveGroupoidActionToConnectedCovering_full [IsConnected B] :
    (transitiveGroupoidActionToConnectedCovering (B := B)).Full where
  map_surjective := by
    intro X Y f
    refine ⟨ObjectProperty.homMk (elementsFunctorOver_natTrans_of_over_hom f.hom), ?_⟩
    apply ObjectProperty.hom_ext
    exact elementsFunctorOver_natTrans_of_over_hom_spec f.hom

/-- The fiber of the projection `CategoryOfElements.π T` over `b`
identifies with the ordinary fiber `T.obj b`. -/
-- A point of the fiber is precisely an element `t : T.obj x` together with an equality `x = b`,
-- so transporting along that equality gives the desired point of `T.obj b`.
@[expose] def elementsProjectionFiberEquiv
    (T : B ⥤ Type v) (b : B) :
    (Functor.Elements.π T).Fiber b ≃ T.obj b where
  toFun x := (show x.1.obj = b from x.2) ▸ x.1.val
  invFun t := ⟨T.elementsMk b t, rfl⟩
  left_inv x := by
    rcases x with ⟨a, ha⟩
    change a.obj = b at ha
    subst b
    rfl
  right_inv t := by
    rfl

/-- Fiber translation for the elements projection agrees with the original functor's map
under the identification of the projection fibers with its values. -/
theorem elementsProjectionFiberEquiv_map (T : B ⥤ Type v)
    (hp : Functor.IsCovering (Functor.Elements.π T)) {x y : B} (f : x ⟶ y)
    (t : (Functor.Elements.π T).Fiber x) :
    elementsProjectionFiberEquiv T y (Functor.IsCovering.fiberTranslationMap hp f t) =
      T.map f (elementsProjectionFiberEquiv T x t) := by
  rcases t with ⟨a, ha⟩
  change a.obj = x at ha
  subst x
  let z := T.elementsMk y (T.map f a.val)
  let g : a ⟶ z := Functor.Elements.homOfMap a z f rfl
  exact congrArg (elementsProjectionFiberEquiv T y)
    (Functor.IsCovering.fiberTranslationMap_map_eq_of_hom hp g)

variable {b : B}

namespace GroupoidOver

/-- A based morphism to a covering projection exists uniquely exactly when the transported
source vertex subgroup lies in the transported target vertex subgroup. -/
theorem existsUnique_hom_iff_mapVertexGroup_range_le
    {X Y : GroupoidOver B} [inst : IsConnected X.left] (hy : Functor.IsCovering Y.projection)
    (e : X.projection.Fiber b) (e' : Y.projection.Fiber b) :
    (∃! h : X ⟶ Y, h.left.obj e.1 = e'.1) ↔
      e.2 ▸ (X.projection.mapVertexGroup e.1).range ≤
        e'.2 ▸ (Y.projection.mapVertexGroup e'.1).range := by
  rcases e with ⟨e, rfl⟩
  constructor
  · rintro ⟨h, hh, huniq⟩
    -- Forgetting the owner packaging reduces the map classification to a lift classification.
    refine (Functor.IsCovering.existsUnique_lift_iff_mapVertexGroup_range_le
      (f := X.projection) hy e e').mp ?_
    refine ⟨h.left, ?_, ?_⟩
    · refine ⟨comm h, ?_⟩
      simpa using hh
    · intro F hF
      have hpack :
          GroupoidOver.homMk F (by simpa using hF.1) = h :=
        huniq (GroupoidOver.homMk F (by simpa using hF.1))
          (by simpa using hF.2)
      simpa using congrArg Over.Hom.left hpack
  · intro hsub
    -- Conversely, repackage the unique lift functor as the unique owner-level morphism.
    rcases (Functor.IsCovering.existsUnique_lift_iff_mapVertexGroup_range_le
      (f := X.projection) hy e e').mpr hsub with
      ⟨F, hF, huniq⟩
    refine ⟨GroupoidOver.homMk F hF.1, ?_, ?_⟩
    · simpa using hF.2
    · intro h hh
      apply Over.OverMorphism.ext
      simpa using
        huniq h.left ⟨comm h, by simpa using hh⟩

/-- A morphism in `GroupoidOver B` is an isomorphism exactly
when it identifies the corresponding basepoint subgroups in `π(B,b)`. -/
theorem isIso_iff_mapVertexGroup_range_eq
    {X Y : GroupoidOver B} [IsConnected X.left] [IsPreconnected Y.left]
    (hx : Functor.IsCovering X.projection) (hy : Functor.IsCovering Y.projection)
    (e : X.projection.Fiber b) (e' : Y.projection.Fiber b)
    (h : X ⟶ Y) (hh : h.left.obj e.1 = e'.1) :
    IsIso h ↔
      e.2 ▸ (X.projection.mapVertexGroup e.1).range =
        e'.2 ▸ (Y.projection.mapVertexGroup e'.1).range := by
  rcases e with ⟨e, rfl⟩
  constructor
  · intro hIso
    let hF : X.left ⥤ Y.left := h.left
    let invH : Y ⟶ X := @CategoryTheory.inv _ _ _ _ h hIso
    let gF : Y.left ⥤ X.left := invH.left
    have hhF : hF.obj e = e'.1 := by
      simpa [hF] using hh
    -- The inverse fixes the chosen target point because the composite is the identity.
    have hgF : gF.obj e'.1 = e := by
      have hcomp : h ≫ invH = 𝟙 _ := @IsIso.hom_inv_id _ _ _ _ h hIso
      have hpoint : gF.obj (hF.obj e) = e := by
        exact congrArg
          (fun k : X ⟶ X ↦ k.left.obj e) hcomp
      simpa [hF, gF, hhF] using hpoint
    have hhOver : hF ⋙ Y.projection = X.projection := by
      simpa [hF] using comm h
    have hle :
        (X.projection.mapVertexGroup e).range ≤
          e'.2 ▸ (Y.projection.mapVertexGroup e'.1).range :=
      Functor.mapVertexGroup_range_le_of_lift
        (p := Y.projection) (f := X.projection) (g := hF) e e' hhOver hhF
    have hgOver : gF ⋙ X.projection = Y.projection := by
      simpa [gF] using comm invH
    have hle'₀ :
        (Y.projection.mapVertexGroup e'.1).range ≤
          e'.2.symm ▸ (X.projection.mapVertexGroup e).range :=
      Functor.mapVertexGroup_range_le_of_lift
        (p := X.projection) (f := Y.projection) (g := gF) e'.1 ⟨e, e'.2.symm⟩ hgOver hgF
    have hle' :
        e'.2 ▸ (Y.projection.mapVertexGroup e'.1).range ≤
          (X.projection.mapVertexGroup e).range := by
      intro γ hγ
      have hγ' :
          eqToHom e'.2 ≫ γ ≫ eqToHom e'.2.symm ∈
            (Y.projection.mapVertexGroup e'.1).range := by
        exact
          (Functor.mem_transport_mapVertexGroup_range_iff e'.2 γ).1 hγ
      have hγ'' :
          eqToHom e'.2 ≫ γ ≫ eqToHom e'.2.symm ∈
            e'.2.symm ▸ (X.projection.mapVertexGroup e).range :=
        hle'₀ hγ'
      have hγ''' :
          eqToHom e'.2.symm ≫
              (eqToHom e'.2 ≫ γ ≫ eqToHom e'.2.symm) ≫
              eqToHom e'.2 ∈
            (X.projection.mapVertexGroup e).range := by
        exact
          (Functor.mem_transport_mapVertexGroup_range_iff e'.2.symm
            (eqToHom e'.2 ≫ γ ≫ eqToHom e'.2.symm)).1 hγ''
      simpa [Category.assoc] using hγ'''
    exact le_antisymm hle hle'
  · intro hEq
    have hY : IsConnected Y.left :=
      { toIsPreconnected := inferInstance, is_nonempty := ⟨e'.1⟩ }
    obtain ⟨g, hg, _huniqg⟩ :=
      (existsUnique_hom_iff_mapVertexGroup_range_le
        (b := X.projection.obj e) (X := Y) (Y := X) (inst := hY)
        hx e' ⟨e, rfl⟩).2
        hEq.symm.le
    let hF : X.left ⥤ Y.left := h.left
    let gF : Y.left ⥤ X.left := g.left
    have hhF : hF.obj e = e'.1 := by
      simpa [hF] using hh
    have hgF : gF.obj e'.1 = e := by
      simpa [gF] using hg
    -- The source-side composite fixes the chosen source point, so uniqueness forces identity.
    let hgFcomp : X.left ⥤ X.left := (h ≫ g).left
    have hhg : hgFcomp.obj e = e := by
      change gF.obj (hF.obj e) = e
      simpa [hhF] using hgF
    obtain ⟨_, _, huniqk⟩ :=
      (existsUnique_hom_iff_mapVertexGroup_range_le
        (X := X) (Y := X) (hy := hx) (e := ⟨e, rfl⟩) (e' := ⟨e, rfl⟩)).2 le_rfl
    have h_comp_g : h ≫ g = 𝟙 _ :=
      (huniqk (h ≫ g) (by simpa [hgFcomp] using hhg)).trans
        (huniqk (𝟙 _) rfl).symm
    -- The target-side composite fixes the chosen target point, so uniqueness gives the other identity.
    let ghFcomp : Y.left ⥤ Y.left := (g ≫ h).left
    have hgh : ghFcomp.obj e'.1 = e'.1 := by
      change hF.obj (gF.obj e'.1) = e'.1
      simpa [hgF] using hhF
    obtain ⟨_, _, huniqk'⟩ :=
      (existsUnique_hom_iff_mapVertexGroup_range_le
        (X := Y) (Y := Y) (inst := hY) (hy := hy) (e := e') (e' := e')).2 le_rfl
    have g_comp_h : g ≫ h = 𝟙 _ :=
      (huniqk' (g ≫ h) (by simpa [ghFcomp] using hgh)).trans
        (huniqk' (𝟙 _) rfl).symm
    exact ⟨⟨g, h_comp_g, g_comp_h⟩⟩

end GroupoidOver

end CategoryTheory

end
