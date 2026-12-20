/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.CategoryTheory.Sites.Grothendieck

/-!
# Objects and morphisms represented by cover descent data

An object is a covering sieve with an actual descent datum. A morphism is a
descent morphism on an actual common refinement, modulo further refinement.
The constructors use sieve pullback and intersection directly, without choosing
from a stack-effectiveness or equivalence theorem.
-/

set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory Opposite GrothendieckTopology
open Pseudofunctor.LocallyDiscreteOpToCat

noncomputable section

universe u v uF vF

namespace CategoryTheory.Functor.StackificationConstruction.DescentCompletion

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vF, uF})

private def descentLaws {U : C} (R : J.Cover U)
    (obj : ∀ I : R.Arrow, F.obj (.mk (op I.Y)))
    (hom : ∀ {Y : C} (q : Y ⟶ U) {I L : R.Arrow}
      (f : Y ⟶ I.Y) (g : Y ⟶ L.Y) (_ : f ≫ I.f = q) (_ : g ≫ L.f = q),
      (F.map f.op.toLoc).toFunctor.obj (obj I) ⟶ (F.map g.op.toLoc).toFunctor.obj (obj L)) : Prop :=
  (∀ {Y' Y : C} (k : Y' ⟶ Y) (q : Y ⟶ U) (q' : Y' ⟶ U) (hq : k ≫ q = q')
    {I L : R.Arrow} (f : Y ⟶ I.Y) (g : Y ⟶ L.Y) (hf : f ≫ I.f = q) (hg : g ≫ L.f = q)
    (kf : Y' ⟶ I.Y) (kg : Y' ⟶ L.Y) (hkf : k ≫ f = kf) (hkg : k ≫ g = kg),
    pullHom (hom q f g hf hg) k kf kg hkf hkg =
      hom q' kf kg (by rw [← hkf, Category.assoc, hf, hq])
        (by rw [← hkg, Category.assoc, hg, hq])) ∧
  (∀ {Y : C} (q : Y ⟶ U) {I : R.Arrow} (f : Y ⟶ I.Y) (hf : f ≫ I.f = q),
    hom q f f hf hf = 𝟙 _) ∧
  (∀ {Y : C} (q : Y ⟶ U) {I L M : R.Arrow}
    (f : Y ⟶ I.Y) (g : Y ⟶ L.Y) (h : Y ⟶ M.Y)
    (hf : f ≫ I.f = q) (hg : g ≫ L.f = q) (hh : h ≫ M.f = q),
    hom q f g hf hg ≫ hom q g h hg hh = hom q f h hf hh)

private def descentHomComm {U : C} {R : J.Cover U}
    (D E : F.DescentData (fun I : R.Arrow ↦ I.f)) (hom : ∀ I, D.obj I ⟶ E.obj I) : Prop :=
  ∀ {Y : C} (q : Y ⟶ U) {I L : R.Arrow} (f : Y ⟶ I.Y) (g : Y ⟶ L.Y)
    (hf : f ≫ I.f = q) (hg : g ≫ L.f = q),
    (F.map f.op.toLoc).toFunctor.map (hom I) ≫ E.hom q f g hf hg =
      D.hom q f g hf hg ≫ (F.map g.op.toLoc).toFunctor.map (hom L)

private def restrictDatumObj {U : C} {R S : J.Cover U}
    (D : F.DescentData (fun I : S.Arrow ↦ I.f)) (h : R ≤ S) (I : R.Arrow) :
    F.obj (.mk (op I.Y)) := D.obj ⟨I.Y, I.f, h I.f I.hf⟩

private def restrictDatumHom {U : C} {R S : J.Cover U}
    (D : F.DescentData (fun I : S.Arrow ↦ I.f)) (h : R ≤ S)
    {T : C} (q : T ⟶ U) {I L : R.Arrow} (k : T ⟶ I.Y) (l : T ⟶ L.Y)
    (hk : k ≫ I.f = q) (hl : l ≫ L.f = q) :
    (F.map k.op.toLoc).toFunctor.obj (restrictDatumObj J F D h I) ⟶
      (F.map l.op.toLoc).toFunctor.obj (restrictDatumObj J F D h L) :=
  D.hom q (i₁ := ⟨I.Y, I.f, h I.f I.hf⟩) (i₂ := ⟨L.Y, L.f, h L.f L.hf⟩) k l hk hl

/-- An actual cover and an actual compatible descent datum. -/
structure ObjectData (U : C) where
  /-- The covering sieve on which the data are represented. -/
  cover : J.Cover U
  /-- The descent datum on the chosen covering sieve. -/
  datum : F.DescentData (fun I : cover.Arrow ↦ I.f)

namespace RawHom

end RawHom

namespace ObjectData

end ObjectData

end CategoryTheory.Functor.StackificationConstruction.DescentCompletion
