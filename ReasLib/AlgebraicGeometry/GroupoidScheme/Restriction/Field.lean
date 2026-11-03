/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Restriction.Presentation

/-!
# Restriction of groupoid schemes along field extensions

This module records the standard field-extension restriction of a groupoid scheme whose object
scheme is a field spectrum, together with the morphism properties of its defining diagram.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The morphism `Spec k' ⟶ G.U.left` induced by a field homomorphism `ι : k →+* k'`
and an identification `Spec k ≅ G.U.left`. -/
abbrev fieldRestrictionMap {S : Scheme.{u}} (G : GroupoidScheme S) {k k' : Type u}
    [Field k] [Field k'] (eU : Spec (CommRingCat.of k) ≅ G.U.left) (ι : k →+* k') :
    Spec (CommRingCat.of k') ⟶ G.U.left :=
  Spec.map (CommRingCat.ofHom ι) ≫ eU.hom

/-- The object over `S` obtained from a groupoid object by extension of its field of objects. -/
abbrev fieldRestrictionOver {S : Scheme.{u}} (G : GroupoidScheme S) {k k' : Type u}
    [Field k] [Field k'] (eU : Spec (CommRingCat.of k) ≅ G.U.left) (ι : k →+* k') :
    Over S :=
  Over.mk (fieldRestrictionMap G eU ι ≫ G.U.hom)

/-- The canonical morphism over `S` from the field-extension object to the original groupoid
object. -/
abbrev fieldRestriction {S : Scheme.{u}} (G : GroupoidScheme S) {k k' : Type u}
    [Field k] [Field k'] (eU : Spec (CommRingCat.of k) ≅ G.U.left) (ι : k →+* k') :
    fieldRestrictionOver G eU ι ⟶ G.U :=
  Over.homMk (fieldRestrictionMap G eU ι)

private lemma fieldExtensionFaithfullyFlat {k k' : Type u} [Field k] [Field k']
    (ι : k →+* k') : ι.FaithfullyFlat := by
  -- Local instance justification (noncanonical choice): this proof temporarily presents the explicit field homomorphism ι as its induced algebra structure.
  letI : Algebra k k' := ι.toAlgebra
  rw [← ι.algebraMap_toAlgebra, RingHom.faithfullyFlat_algebraMap_iff]
  infer_instance

private lemma surjectiveOfSectionToSpecField {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (e : Spec (CommRingCat.of k) ⟶ X)
    (he : e ≫ f = 𝟙 _) : Surjective f := by
  let _ := he
  -- Local instance justification (proof-local temporary data): the section supplies this point solely for the proof of surjectivity onto the field spectrum.
  letI : Nonempty X := ⟨e default⟩
  simpa using (inferInstance : Surjective f)

private lemma flatToSpecField {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) : Flat f := by
  infer_instance

private lemma universallyOpenToFieldIso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (e : Spec (CommRingCat.of k) ≅ Y) : UniversallyOpen f := by
  let Xover : Over (Spec (CommRingCat.of k)) := Over.mk (f ≫ e.inv)
  have hToSpec : UniversallyOpen Xover.hom := by
    simpa [Xover] using inferInstanceAs (UniversallyOpen Xover.hom)
  simpa using
    (MorphismProperty.cancel_right_of_respectsIso (P := @UniversallyOpen) (f ≫ e.inv) e.hom).2
      hToSpec

section FieldBase

variable {S : Scheme.{u}} (G : GroupoidScheme S)
variable {k : Type u} [Field k]

/-- The source map of a groupoid scheme whose object scheme is a field spectrum is surjective. -/
theorem source_surjective_of_field
    (eU : Spec (CommRingCat.of k) ≅ G.U.left) : Surjective G.s.left := by
  have hId : G.e.left ≫ G.s.left = 𝟙 G.U.left := congrArg Over.Hom.left G.identity_source
  have hSection :
      (eU.hom ≫ G.e.left) ≫ (G.s.left ≫ eU.inv) = 𝟙 (Spec (CommRingCat.of k)) := by
    calc
      (eU.hom ≫ G.e.left) ≫ (G.s.left ≫ eU.inv)
          = eU.hom ≫ G.e.left ≫ G.s.left ≫ eU.inv := by simp [Category.assoc]
      _ = eU.hom ≫ 𝟙 G.U.left ≫ eU.inv := by
        simpa [Category.assoc] using congrArg (fun f ↦ eU.hom ≫ f ≫ eU.inv) hId
      _ = 𝟙 _ := by simp
  have hToSpec : Surjective (G.s.left ≫ eU.inv) :=
    surjectiveOfSectionToSpecField (G.s.left ≫ eU.inv) (eU.hom ≫ G.e.left) hSection
  simpa using
    (MorphismProperty.cancel_right_of_respectsIso (P := @Surjective) (G.s.left ≫ eU.inv)
      eU.hom).2 hToSpec

/-- The source map of a groupoid scheme whose object scheme is a field spectrum is flat. -/
theorem source_flat_of_field
    (eU : Spec (CommRingCat.of k) ≅ G.U.left) : Flat G.s.left := by
  have hToSpec : Flat (G.s.left ≫ eU.inv) := flatToSpecField (G.s.left ≫ eU.inv)
  simpa using
    (MorphismProperty.cancel_right_of_respectsIso (P := @Flat) (G.s.left ≫ eU.inv) eU.hom).2
      hToSpec

/-- The source map of a groupoid scheme whose object scheme is a field spectrum is universally
open. -/
theorem source_universallyOpen_of_field
    (eU : Spec (CommRingCat.of k) ≅ G.U.left) : UniversallyOpen G.s.left := by
  exact universallyOpenToFieldIso G.s.left eU

/-- The target map of a groupoid scheme whose object scheme is a field spectrum is surjective. -/
theorem target_surjective_of_field
    (eU : Spec (CommRingCat.of k) ≅ G.U.left) : Surjective G.t.left := by
  have hId : G.e.left ≫ G.t.left = 𝟙 G.U.left := congrArg Over.Hom.left G.identity_target
  have hSection :
      (eU.hom ≫ G.e.left) ≫ (G.t.left ≫ eU.inv) = 𝟙 (Spec (CommRingCat.of k)) := by
    calc
      (eU.hom ≫ G.e.left) ≫ (G.t.left ≫ eU.inv)
          = eU.hom ≫ G.e.left ≫ G.t.left ≫ eU.inv := by simp [Category.assoc]
      _ = eU.hom ≫ 𝟙 G.U.left ≫ eU.inv := by
        simpa [Category.assoc] using congrArg (fun f ↦ eU.hom ≫ f ≫ eU.inv) hId
      _ = 𝟙 _ := by simp
  have hToSpec : Surjective (G.t.left ≫ eU.inv) :=
    surjectiveOfSectionToSpecField (G.t.left ≫ eU.inv) (eU.hom ≫ G.e.left) hSection
  simpa using
    (MorphismProperty.cancel_right_of_respectsIso (P := @Surjective) (G.t.left ≫ eU.inv)
      eU.hom).2 hToSpec

/-- The target map of a groupoid scheme whose object scheme is a field spectrum is flat. -/
theorem target_flat_of_field
    (eU : Spec (CommRingCat.of k) ≅ G.U.left) : Flat G.t.left := by
  have hToSpec : Flat (G.t.left ≫ eU.inv) := flatToSpecField (G.t.left ≫ eU.inv)
  simpa using
    (MorphismProperty.cancel_right_of_respectsIso (P := @Flat) (G.t.left ≫ eU.inv) eU.hom).2
      hToSpec

/-- The target map of a groupoid scheme whose object scheme is a field spectrum is universally
open. -/
theorem target_universallyOpen_of_field
    (eU : Spec (CommRingCat.of k) ≅ G.U.left) : UniversallyOpen G.t.left := by
  exact universallyOpenToFieldIso G.t.left eU

end FieldBase

section FieldRestriction

variable {S : Scheme.{u}} (G : GroupoidScheme S)
variable {k k' : Type u} [Field k] [Field k']
variable (eU : Spec (CommRingCat.of k) ≅ G.U.left) (ι : k →+* k')

/-- The field-extension morphism on groupoid objects is surjective. -/
theorem fieldRestriction_surjective :
    Surjective (fieldRestriction G eU ι).left := by
  change Surjective (fieldRestrictionMap G eU ι)
  have hSpec : Surjective (Spec.map (CommRingCat.ofHom ι)) := by
    exact (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom ι)).2
      (fieldExtensionFaithfullyFlat ι) |>.2
  simpa [fieldRestrictionMap] using
    (MorphismProperty.cancel_right_of_respectsIso (P := @Surjective)
      (Spec.map (CommRingCat.ofHom ι)) eU.hom).2 hSpec

/-- The field-extension morphism on groupoid objects is flat. -/
theorem fieldRestriction_flat : Flat (fieldRestriction G eU ι).left := by
  change Flat (fieldRestrictionMap G eU ι)
  have hSpec : Flat (Spec.map (CommRingCat.ofHom ι)) := by
    exact (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom ι)).2
      (fieldExtensionFaithfullyFlat ι) |>.1
  simpa [fieldRestrictionMap] using
    (MorphismProperty.cancel_right_of_respectsIso (P := @Flat)
      (Spec.map (CommRingCat.ofHom ι)) eU.hom).2 hSpec

/-- The field-extension morphism on groupoid objects is universally open. -/
theorem fieldRestriction_universallyOpen :
    UniversallyOpen (fieldRestriction G eU ι).left := by
  change UniversallyOpen (fieldRestrictionMap G eU ι)
  exact universallyOpenToFieldIso (fieldRestrictionMap G eU ι) eU

private lemma overPullbackFstProperty {X Y Z : Over S} (f : X ⟶ Z) (g : Y ⟶ Z)
    {P : CategoryTheory.MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (hg : P g.left) : P (pullback.fst f g).left := by
  rw [← Over.forget_map, ← CategoryTheory.Limits.PreservesPullback.iso_hom_fst]
  exact (P.cancel_left_of_respectsIso
    (CategoryTheory.Limits.PreservesPullback.iso (Over.forget S) f g).hom
    (Limits.pullback.fst f.left g.left)).mpr (P.pullback_fst f.left g.left hg)

private lemma overPullbackSndProperty {X Y Z : Over S} (f : X ⟶ Z) (g : Y ⟶ Z)
    {P : CategoryTheory.MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (hf : P f.left) : P (pullback.snd f g).left := by
  rw [← Over.forget_map, ← CategoryTheory.Limits.PreservesPullback.iso_hom_snd]
  exact (P.cancel_left_of_respectsIso
    (CategoryTheory.Limits.PreservesPullback.iso (Over.forget S) f g).hom
    (Limits.pullback.snd f.left g.left)).mpr (P.pullback_snd f.left g.left hf)

/-- The projection `R ×_{s, U} U' ⟶ R` in a field restriction is surjective. -/
theorem sourcePullbackFst_surjective :
    Surjective (pullback.fst G.s (fieldRestriction G eU ι)).left := by
  exact overPullbackFstProperty G.s (fieldRestriction G eU ι)
    (fieldRestriction_surjective (G := G) (eU := eU) (ι := ι))

/-- The projection `R ×_{s, U} U' ⟶ R` in a field restriction is flat. -/
theorem sourcePullbackFst_flat : Flat (pullback.fst G.s (fieldRestriction G eU ι)).left := by
  exact overPullbackFstProperty G.s (fieldRestriction G eU ι)
    (fieldRestriction_flat (G := G) (eU := eU) (ι := ι))

/-- The projection `R ×_{s, U} U' ⟶ R` in a field restriction is universally open. -/
theorem sourcePullbackFst_universallyOpen :
    UniversallyOpen (pullback.fst G.s (fieldRestriction G eU ι)).left := by
  exact overPullbackFstProperty G.s (fieldRestriction G eU ι)
    (fieldRestriction_universallyOpen (G := G) (eU := eU) (ι := ι))

/-- The projection `R ×_{s, U} U' ⟶ U'` in a field restriction is surjective. -/
theorem sourcePullbackSnd_surjective :
    Surjective (pullback.snd G.s (fieldRestriction G eU ι)).left := by
  exact overPullbackSndProperty G.s (fieldRestriction G eU ι)
    (source_surjective_of_field G eU)

/-- The projection `R ×_{s, U} U' ⟶ U'` in a field restriction is flat. -/
theorem sourcePullbackSnd_flat : Flat (pullback.snd G.s (fieldRestriction G eU ι)).left := by
  exact overPullbackSndProperty G.s (fieldRestriction G eU ι)
    (source_flat_of_field G eU)

/-- The projection `R ×_{s, U} U' ⟶ U'` in a field restriction is universally open. -/
theorem sourcePullbackSnd_universallyOpen :
    UniversallyOpen (pullback.snd G.s (fieldRestriction G eU ι)).left := by
  exact overPullbackSndProperty G.s (fieldRestriction G eU ι)
    (source_universallyOpen_of_field G eU)

/-- The projection `U' ×_{U, t} R ⟶ U'` in a field restriction is surjective. -/
theorem targetPullbackFst_surjective :
    Surjective (pullback.fst (fieldRestriction G eU ι) G.t).left := by
  exact overPullbackFstProperty (fieldRestriction G eU ι) G.t
    (target_surjective_of_field G eU)

/-- The projection `U' ×_{U, t} R ⟶ U'` in a field restriction is flat. -/
theorem targetPullbackFst_flat : Flat (pullback.fst (fieldRestriction G eU ι) G.t).left := by
  exact overPullbackFstProperty (fieldRestriction G eU ι) G.t
    (target_flat_of_field G eU)

/-- The projection `U' ×_{U, t} R ⟶ U'` in a field restriction is universally open. -/
theorem targetPullbackFst_universallyOpen :
    UniversallyOpen (pullback.fst (fieldRestriction G eU ι) G.t).left := by
  exact overPullbackFstProperty (fieldRestriction G eU ι) G.t
    (target_universallyOpen_of_field G eU)

/-- The projection `U' ×_{U, t} R ⟶ R` in a field restriction is surjective. -/
theorem targetPullbackSnd_surjective :
    Surjective (pullback.snd (fieldRestriction G eU ι) G.t).left := by
  exact overPullbackSndProperty (fieldRestriction G eU ι) G.t
    (fieldRestriction_surjective (G := G) (eU := eU) (ι := ι))

/-- The projection `U' ×_{U, t} R ⟶ R` in a field restriction is flat. -/
theorem targetPullbackSnd_flat : Flat (pullback.snd (fieldRestriction G eU ι) G.t).left := by
  exact overPullbackSndProperty (fieldRestriction G eU ι) G.t
    (fieldRestriction_flat (G := G) (eU := eU) (ι := ι))

/-- The projection `U' ×_{U, t} R ⟶ R` in a field restriction is universally open. -/
theorem targetPullbackSnd_universallyOpen :
    UniversallyOpen (pullback.snd (fieldRestriction G eU ι) G.t).left := by
  exact overPullbackSndProperty (fieldRestriction G eU ι) G.t
    (fieldRestriction_universallyOpen (G := G) (eU := eU) (ι := ι))

end FieldRestriction

end AlgebraicGeometry.GroupoidScheme
