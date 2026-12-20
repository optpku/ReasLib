/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Order.WellFounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing Sequential Diagrams

This leaf provides reindexing of a sequential diagram along a monotone self-map of `ℕ`.
An inflationary map induces a canonical natural transformation to the reindexed diagram;
fixed index maps act functorially on diagrams, with canonical identity and composition
comparisons. Strictly increasing maps give the commonly used subsequence specialization.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.SequentialDiagram

variable {C : Type u} [Category.{v} C]

/-- Reindex a sequential diagram along a monotone self-map of `ℕ`. -/
def reindex (K : ℕ ⥤ C) {s : ℕ → ℕ} (hs : Monotone s) : ℕ ⥤ C :=
  hs.functor ⋙ K

/-- Reindex a morphism of sequential diagrams along a fixed monotone self-map of `ℕ`. -/
def reindexMap {K L : ℕ ⥤ C} {s : ℕ → ℕ} (hs : Monotone s) (f : K ⟶ L) :
    reindex K hs ⟶ reindex L hs :=
  Functor.whiskerLeft hs.functor f

/-- Reindexing along a fixed monotone self-map is an endofunctor on sequential diagrams. -/
def reindexFunctor {s : ℕ → ℕ} (hs : Monotone s) : (ℕ ⥤ C) ⥤ (ℕ ⥤ C) :=
  (Functor.whiskeringLeft ℕ ℕ C).obj hs.functor

namespace Index

/-- The functor induced by the identity monotone map is naturally isomorphic to the identity
functor on the preorder category `ℕ`. -/
def idIso :
    (monotone_id : Monotone (id : ℕ → ℕ)).functor ≅ 𝟭 ℕ :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

/-- The functor induced by a composite of monotone maps is naturally isomorphic to the
composite of their induced functors. -/
def compIso {s t : ℕ → ℕ} (hs : Monotone s) (ht : Monotone t) :
    (ht.comp hs).functor ≅ hs.functor ⋙ ht.functor :=
  NatIso.ofComponents fun _ ↦ Iso.refl _

end Index

/-- Reindexing along the identity map is naturally isomorphic to the identity endofunctor on
sequential diagrams. -/
def reindexFunctorIdIso :
    reindexFunctor (C := C) (monotone_id : Monotone (id : ℕ → ℕ)) ≅ 𝟭 (ℕ ⥤ C) :=
  (Functor.whiskeringLeft ℕ ℕ C).mapIso Index.idIso ≪≫
    Functor.whiskeringLeftObjIdIso

/-- Reindexing along a composite is naturally isomorphic to applying the two reindexing
endofunctors successively. -/
def reindexFunctorCompIso {s t : ℕ → ℕ} (hs : Monotone s) (ht : Monotone t) :
    reindexFunctor (C := C) (ht.comp hs) ≅
      reindexFunctor (C := C) ht ⋙ reindexFunctor (C := C) hs :=
  (Functor.whiskeringLeft ℕ ℕ C).mapIso (Index.compIso hs ht) ≪≫
    Functor.whiskeringLeftObjCompIso hs.functor ht.functor

/-- A sequential diagram reindexed by the identity map is canonically isomorphic to the
original diagram. -/
def reindexIdIso (K : ℕ ⥤ C) :
    reindex K (monotone_id : Monotone (id : ℕ → ℕ)) ≅ K :=
  reindexFunctorIdIso.app K

/-- Reindexing a sequential diagram along a composite agrees, up to canonical isomorphism,
with successive reindexing. -/
def reindexCompIso (K : ℕ ⥤ C) {s t : ℕ → ℕ} (hs : Monotone s) (ht : Monotone t) :
    reindex K (ht.comp hs) ≅ reindex (reindex K ht) hs :=
  (reindexFunctorCompIso hs ht).app K

namespace reindexFunctorIdIso

end reindexFunctorIdIso

namespace reindexIdIso

end reindexIdIso

namespace reindexFunctorCompIso

end reindexFunctorCompIso

namespace reindexCompIso

end reindexCompIso

namespace toReindexNatTrans

end toReindexNatTrans

/-- The subsequence of a sequential diagram selected by a strictly increasing map. -/
@[stacks 0CRJ "strictly increasing subsequence diagram"]
def subsequence (K : ℕ ⥤ C) {s : ℕ → ℕ} (hs : StrictMono s) : ℕ ⥤ C :=
  reindex K hs.monotone

/-- Reindex a morphism of sequential diagrams along a strictly increasing subsequence. -/
def subsequenceMap {K L : ℕ ⥤ C} {s : ℕ → ℕ} (hs : StrictMono s) (f : K ⟶ L) :
    subsequence K hs ⟶ subsequence L hs :=
  reindexMap hs.monotone f

/-- A fixed strictly increasing subsequence defines an endofunctor on sequential diagrams. -/
@[stacks 0CRJ "functorial strictly increasing subsequence reindexing"]
def subsequenceFunctor {s : ℕ → ℕ} (hs : StrictMono s) : (ℕ ⥤ C) ⥤ (ℕ ⥤ C) :=
  reindexFunctor hs.monotone

namespace toSubsequenceNatTrans

end toSubsequenceNatTrans

end CategoryTheory.SequentialDiagram
