/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DisplayedCategory.Total.Transport

/-!
# Functors of displayed categories

This file owns maps of displayed categories over a functor of base categories.  The induced
functor on total categories is kept separate from the displayed data, so downstream constructions
can use either the dependent map or its ordinary total-category realization.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u' v'' u'' v''' u'''

set_option linter.checkUnivs false in
/-- A functor between displayed categories lying over a functor of base categories. -/
@[stacks 015N "functor between displayed categories"]
structure DisplayedFunctor
    {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
    (D : DisplayedCategory C) (E : DisplayedCategory C') (F : C ⥤ C') where
  /-- The map on displayed objects over each base object. -/
  obj : {X : C} → D.obj X → E.obj (F.obj X)
  /-- The map on displayed morphisms over a base morphism. -/
  map : {X Y : C} → {f : X ⟶ Y} → {x : D.obj X} → {y : D.obj Y} →
    D.Hom f x y → E.Hom (F.map f) (obj x) (obj y)
  /-- Compatibility with displayed identities, transported along the base functor law. -/
  map_id : ∀ {X : C} (x : D.obj X),
    DisplayedCategory.Hom.cast E (F.map_id X) (map (D.id x)) = E.id (obj x)
  /-- Compatibility with displayed composition, transported along the base functor law. -/
  map_comp : ∀ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {x : D.obj X} {y : D.obj Y} {z : D.obj Z}
    (φ : D.Hom f x y) (ψ : D.Hom g y z),
    DisplayedCategory.Hom.cast E (F.map_comp f g) (map (D.comp φ ψ)) =
      E.comp (map φ) (map ψ)

namespace DisplayedFunctor

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
variable {D : DisplayedCategory C} {E : DisplayedCategory C'} {F : C ⥤ C'}

/-- Reindex displayed-functor data along an equality of the underlying base functors.

This is the canonical dependent equality operation for clients which obtain two definitionally
different presentations of the same base functor.  It changes no displayed data beyond the
necessary `Eq.rec` transport. -/
def reindex {F G : C ⥤ C'} (h : F = G)
    (Φ : DisplayedFunctor D E F) : DisplayedFunctor D E G := h ▸ Φ

/-- Reindexing a displayed functor along reflexivity leaves it unchanged. -/
@[simp]
theorem reindex_rfl {F : C ⥤ C'} (Φ : DisplayedFunctor D E F) :
    reindex rfl Φ = Φ := rfl

/-- Successive displayed-functor reindexings combine by equality transitivity. -/
@[simp]
theorem reindex_trans {F G H : C ⥤ C'} (h : F = G) (k : G = H)
    (Φ : DisplayedFunctor D E F) :
    reindex k (reindex h Φ) = reindex (h.trans k) Φ := by
  cases h
  cases k
  rfl

/-- The displayed-object map of a reindexed displayed functor is canonical object transport. -/
@[simp]
theorem reindex_obj {F G : C ⥤ C'} (h : F = G)
    (Φ : DisplayedFunctor D E F) {X : C} (x : D.obj X) :
    (reindex h Φ).obj x =
      DisplayedCategory.Obj.cast E
        (congrArg (fun K : C ⥤ C' => K.obj X) h) (Φ.obj x) := by
  cases h
  rfl

/-- The displayed-morphism map of a reindexed displayed functor is the canonical dependent
transport of the original map. -/
@[simp]
theorem reindex_map {F G : C ⥤ C'} (h : F = G)
    (Φ : DisplayedFunctor D E F) {X Y : C} {f : X ⟶ Y}
    {x : D.obj X} {y : D.obj Y} (φ : D.Hom f x y) :
    HEq ((reindex h Φ).map φ) (Φ.map φ) := by
  cases h
  rfl

/-- Displayed functors over a fixed base functor are determined by their object and morphism
maps.  Heterogeneous equality is the natural comparison for morphism maps whose endpoints are
only propositionally equal. -/
@[ext]
theorem ext {Φ Ψ : DisplayedFunctor D E F}
    (h_obj : ∀ {X : C} (x : D.obj X), Φ.obj x = Ψ.obj x)
    (h_map : ∀ {X Y : C} {f : X ⟶ Y} {x : D.obj X} {y : D.obj Y}
      (φ : D.Hom f x y), HEq (Φ.map φ) (Ψ.map φ)) :
    Φ = Ψ := by
  obtain ⟨obj, map, map_id, map_comp⟩ := Φ
  obtain ⟨obj', map', map_id', map_comp'⟩ := Ψ
  have h_obj' : @obj = @obj' := by
    funext X x
    exact h_obj x
  cases h_obj'
  have h_map' : @map = @map' := by
    funext X Y f x y φ
    exact eq_of_heq (h_map φ)
  cases h_map'
  rfl

/-- The identity displayed functor over the identity base functor. -/
def id (D : DisplayedCategory C) : DisplayedFunctor D D (𝟭 C) where
  obj x := x
  map φ := φ
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem cast_map_cast (Φ : DisplayedFunctor D E F)
    {X Y : C} {f g : X ⟶ Y} {x : D.obj X} {y : D.obj Y}
    (h : f = g) {k : F.obj X ⟶ F.obj Y} (h' : F.map g = k)
    (φ : D.Hom f x y) :
    DisplayedCategory.Hom.cast E h' (Φ.map (DisplayedCategory.Hom.cast D h φ)) =
      DisplayedCategory.Hom.cast E
        ((congrArg (fun a : X ⟶ Y => F.map a) h).trans h') (Φ.map φ) := by
  cases h
  rfl

/-- Composition of displayed functors over composition of base functors. -/
def comp {C'' : Type u''} [Category.{v''} C'']
    {E' : DisplayedCategory C''} {G : C' ⥤ C''}
    (Φ : DisplayedFunctor D E F) (Ψ : DisplayedFunctor E E' G) :
    DisplayedFunctor D E' (F ⋙ G) where
  obj x := Ψ.obj (Φ.obj x)
  map φ := Ψ.map (Φ.map φ)
  map_id := by
    intro X x
    calc
      DisplayedCategory.Hom.cast E' ((F ⋙ G).map_id X)
          (Ψ.map (Φ.map (D.id x))) =
        DisplayedCategory.Hom.cast E' (G.map_id (F.obj X))
          (Ψ.map (DisplayedCategory.Hom.cast E (F.map_id X)
            (Φ.map (D.id x)))) :=
        (cast_map_cast Ψ (F.map_id X) (G.map_id (F.obj X)) _).symm
      _ = E'.id (Ψ.obj (Φ.obj x)) := by rw [Φ.map_id, Ψ.map_id]
  map_comp := by
    intro X Y Z f g x y z φ ψ
    calc
      DisplayedCategory.Hom.cast E' ((F ⋙ G).map_comp f g)
          (Ψ.map (Φ.map (D.comp φ ψ))) =
        DisplayedCategory.Hom.cast E' (G.map_comp (F.map f) (F.map g))
          (Ψ.map (DisplayedCategory.Hom.cast E (F.map_comp f g)
            (Φ.map (D.comp φ ψ)))) :=
        (cast_map_cast Ψ (F.map_comp f g) (G.map_comp (F.map f) (F.map g)) _).symm
      _ = E'.comp (Ψ.map (Φ.map φ)) (Ψ.map (Φ.map ψ)) := by
        rw [Φ.map_comp, Ψ.map_comp]

/- The ordinary functor category identifies these composites only propositionally.  Keeping the
unit laws in reindexed form gives dependent clients the same rewrite surface as ordinary
category composition. -/

/-- The identity displayed functor is a left unit up to the canonical base-functor transport. -/
@[simp]
theorem id_comp {F : C ⥤ C'} (Φ : DisplayedFunctor D E F) :
    reindex (Functor.id_comp F) (comp (id D) Φ) = Φ := rfl

/-- The identity displayed functor is a right unit up to the canonical base-functor transport. -/
@[simp]
theorem comp_id {F : C ⥤ C'} (Φ : DisplayedFunctor D E F) :
    reindex (Functor.comp_id F) (comp Φ (id E)) = Φ := rfl

/-- Displayed-functor composition is associative up to the canonical base-functor transport. -/
@[simp]
theorem assoc {C'' : Type u''} [Category.{v''} C'']
    {C''' : Type u'''} [Category.{v'''} C''']
    {E' : DisplayedCategory C''} {E'' : DisplayedCategory C'''}
    {F : C ⥤ C'} {G : C' ⥤ C''} {H : C'' ⥤ C'''}
    (Φ : DisplayedFunctor D E F) (Ψ : DisplayedFunctor E E' G)
    (Ω : DisplayedFunctor E' E'' H) :
    reindex (Functor.assoc F G H) (comp (comp Φ Ψ) Ω) =
      comp Φ (comp Ψ Ω) := rfl

end DisplayedFunctor

end CategoryTheory
