/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Mathlib.CategoryTheory.Subobject.Basic
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.InvariantImmersion
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Hom
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Sheafification.Lift

/-!
# Locally closed subspaces of quotient sheaves

Pullback along the quotient atlas and quotienting the restricted relation give the
correspondence between locally closed subspaces and invariant locally closed subschemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Limits MorphismProperty
open Functor.relativelyRepresentable

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/-- A locally closed subspace of `U / R` is an fppf sheaf over `S` with a relative immersion
into the quotient sheaf, with respect to `uliftYoneda`. -/
structure LocallyClosedSubspace {S : Scheme.{u}} {U : Over S} (P : PreRelation U)
    [P.IsEtaleEquivalenceRelation] where
  /-- The fppf sheaf underlying the locally closed subspace. -/
  X : Sheaf (Scheme.fppfTopology.over S) (Type (u + 1))
  /-- The inclusion of the subspace into `U / R`. -/
  ι : X ⟶ P.quotientSheaf (Scheme.fppfTopology.over S)
  /-- The inclusion is a relative immersion with respect to `uliftYoneda`. -/
  isImmersion :
    (over (@AlgebraicGeometry.IsImmersion)).relative uliftYoneda.{u + 1} ι.hom

namespace LocallyClosedSubspace

variable {S : Scheme.{u}} {U : Over S} {P : PreRelation U} [P.IsEtaleEquivalenceRelation]

/-- The locally closed subspace determined by a relative immersion into the quotient sheaf. -/
def ofι {X : Sheaf (Scheme.fppfTopology.over S) (Type (u + 1))}
    (ι : X ⟶ P.quotientSheaf (Scheme.fppfTopology.over S))
    (immersion : (over (@AlgebraicGeometry.IsImmersion)).relative uliftYoneda.{u + 1} ι.hom) :
    LocallyClosedSubspace P where
  X := X
  ι := ι
  isImmersion := immersion

/-- A relative immersion of fppf sheaves is a monomorphism of underlying presheaves. -/
instance mono_hom (Z : LocallyClosedSubspace P) : Mono Z.ι.hom := by
  suffices ∀ {T : Over S} {a b : uliftYoneda.{u + 1}.obj T ⟶ Z.X.obj},
      a ≫ Z.ι.hom = b ≫ Z.ι.hom → a = b from
    ⟨fun _ _ h ↦ hom_ext_uliftYoneda (fun _ _ ↦ this (by simp only [Category.assoc, h]))⟩
  intro T a b h
  have : AlgebraicGeometry.IsImmersion (Z.isImmersion.rep.snd (a ≫ Z.ι.hom)).left :=
    Z.isImmersion.property_snd (a ≫ Z.ι.hom)
  have : Mono (Z.isImmersion.rep.snd (a ≫ Z.ι.hom)) := Over.mono_of_mono_left _
  suffices Z.isImmersion.rep.lift (g := a ≫ Z.ι.hom) a (𝟙 T) (by simp) =
      Z.isImmersion.rep.lift b (𝟙 T) (by simp [← h]) by
    simpa using uliftYoneda.congr_map this =≫ Z.isImmersion.rep.fst (a ≫ Z.ι.hom)
  simp only [← cancel_mono (Z.isImmersion.rep.snd (a ≫ Z.ι.hom)), lift_snd]

/-- The inclusion of a locally closed subspace is a relative immersion and a monomorphism
of underlying presheaves. -/
theorem spec (Z : LocallyClosedSubspace P) :
    (over (@AlgebraicGeometry.IsImmersion)).relative uliftYoneda.{u + 1} Z.ι.hom ∧
      Mono Z.ι.hom :=
  ⟨Z.isImmersion, inferInstance⟩

/-- The subobject of the underlying quotient presheaf represented by a locally closed
subspace. -/
def subobject (Z : LocallyClosedSubspace P) :
    Subobject (P.quotientSheaf (Scheme.fppfTopology.over S)).obj :=
  Subobject.mk Z.ι.hom

/-- The subobject of a locally closed subspace is represented by its inclusion. -/
theorem subobject_eq_mk (Z : LocallyClosedSubspace P) :
    Z.subobject = @Subobject.mk _ _ _ _ Z.ι.hom (mono_hom Z) := rfl

/-- Two locally closed subspace presentations are equivalent when their subobjects agree. -/
def subobjectSetoid (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :
    Setoid (LocallyClosedSubspace P) where
  r first second := first.subobject = second.subobject
  iseqv := ⟨fun _ => rfl, fun equality => equality.symm,
    fun first second => first.trans second⟩

/-- Locally closed subspaces of the quotient, independent of their sheaf presentations. -/
def SubobjectClass (P : PreRelation U) [P.IsEtaleEquivalenceRelation] :=
  Quotient (subobjectSetoid P)

private theorem subobject_eq_of_represented_pullbacks
    {V A B : Over S} {F G : (Over S)ᵒᵖ ⥤ Type (u + 1)}
    {f : F ⟶ G} {g : uliftYoneda.{u + 1}.obj V ⟶ G}
    {i : A ⟶ V} {j : B ⟶ V} [Mono i.left] [Mono j.left]
    {a : uliftYoneda.{u + 1}.obj A ⟶ F} {b : uliftYoneda.{u + 1}.obj B ⟶ F}
    (ha : IsPullback a (uliftYoneda.map i) f g)
    (hb : IsPullback b (uliftYoneda.map j) f g) :
    Subobject.mk i.left = Subobject.mk j.left := by
  let e : A ≅ B := uliftYoneda.{u + 1}.preimageIso (ha.isoIsPullback _ _ hb)
  apply Subobject.mk_eq_mk_of_comm i.left j.left ((Over.forget S).mapIso e)
  have w : e.hom ≫ j = i := by
    apply uliftYoneda.{u + 1}.map_injective
    simpa [e] using ha.isoIsPullback_hom_snd hb
  exact congrArg Over.Hom.left w

end LocallyClosedSubspace

namespace InvariantImmersion

variable {S : Scheme.{u}} {U : Over S} {P : PreRelation U} [P.IsEtaleEquivalenceRelation]

end InvariantImmersion

end AlgebraicGeometry.Scheme.PreRelation
