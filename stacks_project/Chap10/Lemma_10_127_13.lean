/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap10.Lemma_10_127_13.Index
public import ReasLib.RingTheory.LocalRing.ULift

@[expose] public section

/-!
# Lemma 10.127.13

@stack 00QX
-/

open scoped TensorProduct Algebra.TensorProduct.Right

universe u v w uR uS uM uN

section

variable {R : Type uR} {S : Type uS} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
variable (f : R →+* S) [IsLocalHom f]
variable {M : Type uM} [AddCommGroup M] [_root_.Module S M]

/-- Helper for Chap10 Lemma 10 127 13: an essentially finite-type algebra over a small base has
a carrier small in the same universe as the base. -/
theorem small_of_essFiniteType_of_small_base {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B] [Small.{w} A] [Algebra.EssFiniteType A B] :
    Small.{w} B := by
  let B₀ := Algebra.EssFiniteType.subalgebra A B
  let M₀ := Algebra.EssFiniteType.submonoid A B
  have hsmallB₀ : Small.{w} B₀ := by
    letI : Algebra.FiniteType A B₀ := inferInstance
    -- Proof comment: the finite-type subalgebra is a quotient of a finite polynomial algebra over
    -- the already-small base.
    rcases (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := B₀)).mp
        (inferInstance : Algebra.FiniteType A B₀) with
      ⟨n, π, hπ⟩
    exact small_of_surjective hπ
  letI : Small.{w} B₀ := hsmallB₀
  have hsmallLoc : Small.{w} (Localization M₀) := by
    -- Proof comment: localizing a small ring is a quotient of a small presentation of fractions.
    exact small_of_surjective Localization.mkHom_surjective
  letI : Small.{w} (Localization M₀) := hsmallLoc
  let eLoc : Localization M₀ ≃+* B :=
    (IsLocalization.algEquiv M₀ (Localization M₀) B).toRingEquiv
  -- Proof comment: the canonical essential-finite-type localization is ring-equivalent to `B`.
  exact small_map eLoc.symm.toEquiv

/-- Helper for Chap10 Lemma 10 127 13: precomposing the target with the inverse of a local ring
equivalence preserves the local-homomorphism property. -/
theorem ringHom_comp_ringEquiv_symm_isLocalHom
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [CommRing C] [IsLocalRing C]
    (g : A →+* B) [IsLocalHom g] (e : C ≃+* B) :
    IsLocalHom (e.symm.toRingHom.comp g) := by
  letI : IsLocalHom e.symm.toRingHom :=
    Function.Surjective.isLocalHom _ e.symm.surjective
  -- Proof comment: the transported map is the original local homomorphism followed by a local
  -- ring equivalence.
  exact RingHom.isLocalHom_comp _ _

/-- Helper for Chap10 Lemma 10 127 13: transport a ring homomorphism through canonical small
models of source and target. -/
noncomputable def smallModelRingHom
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Small.{w} A] [Small.{w} B]
    (φ : A →+* B) :
    Shrink.{w} A →+* Shrink.{w} B :=
  (Shrink.ringEquiv B).symm.toRingHom.comp (φ.comp (Shrink.ringEquiv A).toRingHom)

/-- Helper for Chap10 Lemma 10 127 13: the small-model homomorphism is the conjugate of the
original homomorphism by the shrink equivalences. -/
@[simp] theorem smallModelRingHom_apply
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Small.{w} A] [Small.{w} B]
    (φ : A →+* B) (x : Shrink.{w} A) :
    smallModelRingHom φ x = (Shrink.ringEquiv B).symm (φ ((Shrink.ringEquiv A) x)) := by
  rfl

/-- Helper for Chap10 Lemma 10 127 13: small-model transport preserves identity homomorphisms. -/
theorem smallModelRingHom_id
    {A : Type u} [CommRing A] [Small.{w} A] :
    smallModelRingHom (RingHom.id A) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  -- Proof comment: after unshrinking, the conjugated identity is the original element.
  apply (Shrink.ringEquiv A).injective
  simp [smallModelRingHom]

/-- Helper for Chap10 Lemma 10 127 13: small-model transport preserves composition of
homomorphisms. -/
theorem smallModelRingHom_comp
    {A : Type u} {B : Type v} {C : Type w}
    [CommRing A] [CommRing B] [CommRing C] [Small.{uM} A] [Small.{uM} B] [Small.{uM} C]
    (φ : A →+* B) (ψ : B →+* C) :
    smallModelRingHom (ψ.comp φ) =
      (smallModelRingHom ψ).comp (smallModelRingHom φ) := by
  apply RingHom.ext
  intro x
  -- Proof comment: compare after unshrinking the codomain, where both sides are `ψ (φ x)`.
  apply (Shrink.ringEquiv C).injective
  simp [smallModelRingHom, RingHom.comp_apply]

/-- Helper for Chap10 Lemma 10 127 13: a directed ring system remains directed after replacing
all stages by their small models. -/
theorem smallModelDirectedSystem
    {ι : Type u} [Preorder ι] {T : ι → Type v} [∀ i, CommRing (T i)]
    (τ : ∀ i j, i ≤ j → T i →+* T j)
    [DirectedSystem T (fun i j h ↦ τ i j h)] [∀ i, Small.{w} (T i)] :
    DirectedSystem (fun i ↦ Shrink.{w} (T i)) (fun i j h ↦ smallModelRingHom (τ i j h)) where
  map_self := by
    intro i x
    -- Proof comment: the transported self-map reduces to the original directed-system self-map.
    apply (Shrink.ringEquiv (T i)).injective
    simpa [smallModelRingHom, RingHom.comp_apply] using
      DirectedSystem.map_self (f := fun i j h ↦ τ i j h) ((Shrink.ringEquiv (T i)) x)
  map_map := by
    intro k j i hij hjk x
    -- Proof comment: after unshrinking, composition is the original directed-system composition.
    apply (Shrink.ringEquiv (T k)).injective
    simpa [smallModelRingHom, RingHom.comp_apply] using
      DirectedSystem.map_map (f := fun i j h ↦ τ i j h) hij hjk
        ((Shrink.ringEquiv (T i)) x)

/-- Helper for Chap10 Lemma 10 127 13: the direct limit of a stagewise small-model replacement is
canonically ring-equivalent to the original direct limit. -/
noncomputable def directLimit_smallModelRingEquiv
    {ι : Type u} [Preorder ι] {T : ι → Type v} [∀ i, CommRing (T i)]
    (τ : ∀ i j, i ≤ j → T i →+* T j)
    [DirectedSystem T (fun i j h ↦ τ i j h)] [∀ i, Small.{w} (T i)] :
    Ring.DirectLimit (fun i ↦ Shrink.{w} (T i)) (fun i j h ↦ smallModelRingHom (τ i j h)) ≃+*
      Ring.DirectLimit T (fun i j h ↦ τ i j h) := by
  letI : DirectedSystem (fun i ↦ Shrink.{w} (T i))
      (fun i j h ↦ smallModelRingHom (τ i j h)) :=
    smallModelDirectedSystem τ
  let toOriginal :
      Ring.DirectLimit (fun i ↦ Shrink.{w} (T i)) (fun i j h ↦ smallModelRingHom (τ i j h)) →+*
        Ring.DirectLimit T (fun i j h ↦ τ i j h) :=
    Ring.DirectLimit.map (fun i ↦ (Shrink.ringEquiv (T i)).toRingHom)
      (fun i j h ↦ by
        -- Proof comment: unshrinking commutes with the transported transition maps.
        ext x
        simp [smallModelRingHom, RingHom.comp_apply])
  let toSmall :
      Ring.DirectLimit T (fun i j h ↦ τ i j h) →+*
        Ring.DirectLimit (fun i ↦ Shrink.{w} (T i)) (fun i j h ↦ smallModelRingHom (τ i j h)) :=
    Ring.DirectLimit.map (fun i ↦ (Shrink.ringEquiv (T i)).symm.toRingHom)
      (fun i j h ↦ by
        -- Proof comment: shrinking the original transition is the transported transition.
        ext x
        simp [smallModelRingHom, RingHom.comp_apply])
  refine RingEquiv.ofRingHom toOriginal toSmall ?_ ?_
  ·
    -- Proof comment: both composites agree on every original-stage generator.
    apply Ring.DirectLimit.hom_ext
    intro i
    ext x
    simp [toOriginal, toSmall, RingHom.comp_apply]
  ·
    -- Proof comment: the same generator check proves the inverse law for small-model generators.
    apply Ring.DirectLimit.hom_ext
    intro i
    ext x
    simp [toOriginal, toSmall, RingHom.comp_apply]

/-- Helper for Chap10 Lemma 10 127 13: the direct-limit small-model equivalence sends each
small-stage generator to the corresponding original-stage generator. -/
@[simp] theorem directLimit_smallModelRingEquiv_of
    {ι : Type u} [Preorder ι] {T : ι → Type v} [∀ i, CommRing (T i)]
    (τ : ∀ i j, i ≤ j → T i →+* T j)
    [DirectedSystem T (fun i j h ↦ τ i j h)] [∀ i, Small.{w} (T i)]
    (i : ι) (x : Shrink.{w} (T i)) :
    directLimit_smallModelRingEquiv (T := T) τ
        (Ring.DirectLimit.of (fun j ↦ Shrink.{w} (T j))
          (fun j k h ↦ smallModelRingHom (τ j k h)) i x) =
      Ring.DirectLimit.of T (fun j k h ↦ τ j k h) i ((Shrink.ringEquiv (T i)) x) := by
  -- Proof comment: the forward map is induced by unshrinking each stage.
  rfl

/-- Helper for Chap10 Lemma 10 127 13: postcomposing a local homomorphism with the inverse
small-model equivalence preserves locality. -/
theorem smallModelCodomainRingHom_isLocalHom
    {A : Type u} {B : Type v} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [Small.{w} B] (φ : A →+* B) [IsLocalHom φ] :
    IsLocalHom ((Shrink.ringEquiv B).symm.toRingHom.comp φ) := by
  letI : IsLocalRing (Shrink.{w} B) := RingEquiv.isLocalRing (Shrink.ringEquiv B).symm
  -- Proof comment: this is locality of the original map followed by a local ring equivalence.
  exact ringHom_comp_ringEquiv_symm_isLocalHom φ (Shrink.ringEquiv B)

/-- Helper for Chap10 Lemma 10 127 13: transporting a local homomorphism through the canonical
small models of source and target preserves locality. -/
theorem smallModelRingHom_isLocalHom
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Small.{w} A] [Small.{w} B]
    (φ : A →+* B) [IsLocalHom φ] :
    IsLocalHom (smallModelRingHom φ) := by
  haveI : IsLocalHom (Shrink.ringEquiv A).toRingHom :=
    ⟨fun a ha ↦ by
      -- Proof comment: transport the unit back along the inverse equivalence.
      simpa using (Shrink.ringEquiv A).symm.toRingHom.isUnit_map ha⟩
  haveI : IsLocalHom (Shrink.ringEquiv B).symm.toRingHom :=
    ⟨fun b hb ↦ by
      -- Proof comment: transport the unit back along the forward equivalence.
      simpa using (Shrink.ringEquiv B).toRingHom.isUnit_map hb⟩
  haveI : IsLocalHom (φ.comp (Shrink.ringEquiv A).toRingHom) :=
    RingHom.isLocalHom_comp _ _
  -- Proof comment: the small-model map is the conjugate of `φ` by the two shrink equivalences,
  -- and locality is stable under composition with the (surjective) equivalences.
  exact RingHom.isLocalHom_comp
    (Shrink.ringEquiv B).symm.toRingHom (φ.comp (Shrink.ringEquiv A).toRingHom)

/-- Helper for Chap10 Lemma 10 127 13: postcomposing an essentially finite-type map with the
inverse small-model equivalence preserves essential finite type. -/
theorem smallModelCodomainRingHom_essFiniteType
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Small.{w} B]
    (φ : A →+* B) (hφ : φ.EssFiniteType) :
    ((Shrink.ringEquiv B).symm.toRingHom.comp φ).EssFiniteType := by
  have htarget : (Shrink.ringEquiv B).symm.toRingHom.EssFiniteType :=
    (RingHom.FiniteType.of_surjective _ (Shrink.ringEquiv B).symm.surjective).essFiniteType
  -- Proof comment: essential finite type is stable under composition.
  exact hφ.comp htarget

namespace DirectedLocalHomApproximation

/-- Helper for Chap10 Lemma 10 127 13: after shrinking target stages, the original source-stage
commutative square remains commutative. -/
theorem targetShrink_comm
    {T : Type uR} [CommRing T] [IsLocalRing T] {g : R →+* T}
    (A : DirectedLocalHomApproximation.{uR, uR, uR} g)
    [∀ i : A.Λ, Small.{uS} (A.SStage i)] {i j : A.Λ} (h : i ≤ j) :
    ((Shrink.ringEquiv (A.SStage j)).symm.toRingHom.comp (A.stageMap j)).comp (A.map i j h) =
      (smallModelRingHom (A.targetMap i j h)).comp
        ((Shrink.ringEquiv (A.SStage i)).symm.toRingHom.comp (A.stageMap i)) := by
  apply RingHom.ext
  intro x
  -- Proof comment: compare after unshrinking the later target stage, where this is exactly
  -- `A.comm h` evaluated at `x`.
  apply (Shrink.ringEquiv (A.SStage j)).injective
  have hcomm := congrArg (fun φ : A.RStage i →+* A.SStage j ↦ φ x) (A.comm h)
  simpa [smallModelRingHom, RingHom.comp_apply] using hcomm

/-- Helper for Chap10 Lemma 10 127 13: the target colimit square survives shrinking the target
stages and then applying a target ring equivalence. -/
theorem targetShrink_colimit_comm
    {T : Type uR} [CommRing T] [IsLocalRing T] (e : T ≃+* S)
    (A : DirectedLocalHomApproximation.{uR, uR, uR} (e.symm.toRingHom.comp f))
    [∀ i : A.Λ, Small.{uS} (A.SStage i)] :
    ((directLimit_smallModelRingEquiv (T := A.SStage)
        (fun i j h ↦ A.targetMap i j h)).trans A.targetColimit |>.trans e).toRingHom.comp
        (Ring.DirectLimit.map
          (fun i ↦ (Shrink.ringEquiv (A.SStage i)).symm.toRingHom.comp (A.stageMap i))
          (fun _ _ h ↦ A.targetShrink_comm h)) =
      f.comp A.colimitIso.toRingHom := by
  apply Ring.DirectLimit.hom_ext
  intro i
  ext x
  have hA :=
    congrArg
      (fun φ : Ring.DirectLimit A.RStage (fun j k h ↦ A.map j k h) →+* T ↦
        e (φ (Ring.DirectLimit.of A.RStage (fun j k h ↦ A.map j k h) i x)))
      A.colimit_comm
  -- Proof comment: on a source-stage generator, the shrunken target direct limit first restores
  -- the original target generator; the original colimit square then gives `e (e.symm (f _))`.
  simpa [RingHom.comp_apply, Ring.DirectLimit.map_apply_of] using hA

/-- Helper for Chap10 Lemma 10 127 13: shrink only the target stages of a same-universe
approximation and compose its target colimit with a target ring equivalence. -/
noncomputable def targetShrinkSameIndex
    {T : Type uR} [CommRing T] [IsLocalRing T] (e : T ≃+* S)
    (A : DirectedLocalHomApproximation.{uR, uR, uR} (e.symm.toRingHom.comp f))
    (hsmall : ∀ i : A.Λ, Small.{uS} (A.SStage i)) :
    DirectedLocalHomApproximation.{uR, uS, uR} f :=
  letI : ∀ i : A.Λ, Small.{uS} (A.SStage i) := hsmall
  { Λ := A.Λ
    instPreorder := inferInstance
    instNonempty := inferInstance
    instDirectedOrder := inferInstance
    RStage := A.RStage
    instCommRingRStage := fun i ↦ A.instCommRingRStage i
    map := A.map
    instDirectedSystemRStage := inferInstance
    colimitIso := A.colimitIso
    instIsLocalRingRStage := fun i ↦ A.instIsLocalRingRStage i
    map_isLocalHom := A.map_isLocalHom
    SStage := fun i ↦ Shrink.{uS} (A.SStage i)
    instCommRingSStage := fun _ ↦ inferInstance
    instIsLocalRingSStage := fun i ↦ RingEquiv.isLocalRing (Shrink.ringEquiv (A.SStage i)).symm
    stageMap := fun i ↦ (Shrink.ringEquiv (A.SStage i)).symm.toRingHom.comp (A.stageMap i)
    stageMap_isLocalHom := fun i ↦ smallModelCodomainRingHom_isLocalHom (A.stageMap i)
    targetMap := fun i j h ↦ smallModelRingHom (A.targetMap i j h)
    targetMap_isLocalHom := fun i j h ↦ smallModelRingHom_isLocalHom (A.targetMap i j h)
    instDirectedSystemTarget := smallModelDirectedSystem (fun i j h ↦ A.targetMap i j h)
    comm := fun {_ _} h ↦ A.targetShrink_comm h
    targetColimit :=
      (directLimit_smallModelRingEquiv (T := A.SStage)
        (fun i j h ↦ A.targetMap i j h)).trans A.targetColimit |>.trans e
    colimit_comm := A.targetShrink_colimit_comm (f := f) e
    source_essFiniteType := fun i ↦ A.source_essFiniteType i
    target_essFiniteType := fun i ↦
      smallModelCodomainRingHom_essFiniteType (A.stageMap i) (A.target_essFiniteType i) }

end DirectedLocalHomApproximation

namespace DirectedLocalHomApproximation

end DirectedLocalHomApproximation

/-- Helper for Chap10 Lemma 10 127 13: `ULift` of a directed order is directed in any target
index universe. -/
instance uliftAny_isDirectedOrder {ι : Type uM} [Preorder ι] [IsDirectedOrder ι] :
    IsDirectedOrder (ULift.{uN} ι) := by
  refine ⟨?_⟩
  intro i j
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i.down j.down
  exact ⟨ULift.up k, hik, hjk⟩

/-- Helper for Chap10 Lemma 10 127 13: a directed ring system stays directed after reindexing by
`ULift.down`. -/
instance uliftAny_directedSystem {ι : Type uM} [Preorder ι]
    (G : ι → Type u) [∀ i, CommRing (G i)]
    (φ : ∀ i j, i ≤ j → G i →+* G j)
    [DirectedSystem G (fun i j h ↦ φ i j h)] :
    DirectedSystem (fun i : ULift.{uN} ι ↦ G i.down) (fun i j h ↦ φ i.down j.down h) where
  map_self := by
    intro i x
    -- Proof comment: the lifted self-map is the original self-map at the underlying index.
    simpa using DirectedSystem.map_self (f := fun i j h ↦ φ i j h) x
  map_map := by
    intro i j k hij hjk x
    -- Proof comment: the lifted composition law is exactly the original composition law at
    -- underlying indices.
    simpa using DirectedSystem.map_map (f := fun i j h ↦ φ i j h) hij hjk x

/-- Helper for Chap10 Lemma 10 127 13: the direct limit of a `ULift`-reindexed system maps to the
original direct limit by forgetting the lifted index. -/
noncomputable def directLimit_uliftAnyToOriginal {ι : Type uM} [Preorder ι]
    (G : ι → Type u) [∀ i, CommRing (G i)]
    (φ : ∀ i j, i ≤ j → G i →+* G j)
    [DirectedSystem G (fun i j h ↦ φ i j h)] :
    Ring.DirectLimit (fun i : ULift.{uN} ι ↦ G i.down) (fun i j h ↦ φ i.down j.down h) →+*
      Ring.DirectLimit G (fun i j h ↦ φ i j h) :=
  Ring.DirectLimit.lift
    (fun i : ULift.{uN} ι ↦ G i.down) (fun i j h ↦ φ i.down j.down h)
    (Ring.DirectLimit G (fun i j h ↦ φ i j h))
    (fun i ↦ Ring.DirectLimit.of G (fun i j h ↦ φ i j h) i.down)
    (by
      intro i j hij x
      simpa using (Ring.DirectLimit.of_f hij x))

/-- Helper for Chap10 Lemma 10 127 13: forgetting the lifted index sends a lifted stage generator
to the corresponding original stage generator. -/
@[simp] theorem directLimit_uliftAnyToOriginal_of {ι : Type uM} [Preorder ι]
    (G : ι → Type u) [∀ i, CommRing (G i)]
    (φ : ∀ i j, i ≤ j → G i →+* G j)
    [DirectedSystem G (fun i j h ↦ φ i j h)]
    (i : ULift.{uN} ι) (x : G i.down) :
    directLimit_uliftAnyToOriginal (G := G) (φ := φ)
        (Ring.DirectLimit.of (fun j : ULift.{uN} ι ↦ G j.down)
          (fun j k h ↦ φ j.down k.down h) i x) =
      Ring.DirectLimit.of G (fun j k h ↦ φ j k h) i.down x := by
  -- Proof comment: this is the universal property computation for the direct-limit lift.
  simpa [directLimit_uliftAnyToOriginal] using
    (Ring.DirectLimit.lift_of
      (G := fun j : ULift.{uN} ι ↦ G j.down)
      (f := fun j k h ↦ φ j.down k.down h)
      (P := Ring.DirectLimit G (fun j k h ↦ φ j k h))
      (g := fun j ↦ Ring.DirectLimit.of G (fun j k h ↦ φ j k h) j.down)
      (Hg := by intro i j hij y; rfl)
      i x)

/-- Helper for Chap10 Lemma 10 127 13: the original direct limit maps to the `ULift`-reindexed
direct limit by lifting each index. -/
noncomputable def directLimit_originalToUliftAny {ι : Type uM} [Preorder ι]
    (G : ι → Type u) [∀ i, CommRing (G i)]
    (φ : ∀ i j, i ≤ j → G i →+* G j)
    [DirectedSystem G (fun i j h ↦ φ i j h)] :
    Ring.DirectLimit G (fun i j h ↦ φ i j h) →+*
      Ring.DirectLimit (fun i : ULift.{uN} ι ↦ G i.down) (fun i j h ↦ φ i.down j.down h) :=
  Ring.DirectLimit.lift
    G (fun i j h ↦ φ i j h)
    (Ring.DirectLimit (fun i : ULift.{uN} ι ↦ G i.down) (fun i j h ↦ φ i.down j.down h))
    (fun i ↦ Ring.DirectLimit.of (fun j : ULift.{uN} ι ↦ G j.down)
      (fun j k h ↦ φ j.down k.down h) (ULift.up i))
    (by
      intro i j hij x
      simpa using (Ring.DirectLimit.of_f hij x))

/-- Helper for Chap10 Lemma 10 127 13: lifting an original stage generator gives the corresponding
generator in the lifted-index direct limit. -/
@[simp] theorem directLimit_originalToUliftAny_of {ι : Type uM} [Preorder ι]
    (G : ι → Type u) [∀ i, CommRing (G i)]
    (φ : ∀ i j, i ≤ j → G i →+* G j)
    [DirectedSystem G (fun i j h ↦ φ i j h)]
    (i : ι) (x : G i) :
    directLimit_originalToUliftAny (G := G) (φ := φ)
        (Ring.DirectLimit.of G (fun j k h ↦ φ j k h) i x) =
      Ring.DirectLimit.of (fun j : ULift.{uN} ι ↦ G j.down)
        (fun j k h ↦ φ j.down k.down h) (ULift.up i) x := by
  -- Proof comment: this is again the defining computation for the direct-limit lift.
  simpa [directLimit_originalToUliftAny] using
    (Ring.DirectLimit.lift_of
      (G := G)
      (f := fun j k h ↦ φ j k h)
      (P := Ring.DirectLimit (fun j : ULift.{uN} ι ↦ G j.down)
        (fun j k h ↦ φ j.down k.down h))
      (g := fun i ↦ Ring.DirectLimit.of (fun j : ULift.{uN} ι ↦ G j.down)
        (fun j k h ↦ φ j.down k.down h) (ULift.up i))
      (Hg := by intro i j hij y; rfl)
      i x)

/-- Helper for Chap10 Lemma 10 127 13: reindexing a directed ring system by `ULift` does not
change its direct limit. -/
noncomputable def directLimit_uliftAnyRingEquiv {ι : Type uM} [Preorder ι]
    (G : ι → Type u) [∀ i, CommRing (G i)]
    (φ : ∀ i j, i ≤ j → G i →+* G j)
    [DirectedSystem G (fun i j h ↦ φ i j h)] :
    Ring.DirectLimit (fun i : ULift.{uN} ι ↦ G i.down) (fun i j h ↦ φ i.down j.down h) ≃+*
      Ring.DirectLimit G (fun i j h ↦ φ i j h) :=
  RingEquiv.ofRingHom
    (directLimit_uliftAnyToOriginal (G := G) (φ := φ))
    (directLimit_originalToUliftAny (G := G) (φ := φ))
    (by
      apply Ring.DirectLimit.hom_ext
      intro i
      ext x
      simp [directLimit_uliftAnyToOriginal, directLimit_originalToUliftAny])
    (by
      apply Ring.DirectLimit.hom_ext
      intro i
      ext x
      simp [directLimit_uliftAnyToOriginal, directLimit_originalToUliftAny])

/-- Helper for Chap10 Lemma 10 127 13: the direct-limit equivalence for arbitrary `ULift`
reindexing sends each lifted generator to its original generator. -/
@[simp] theorem directLimit_uliftAnyRingEquiv_of {ι : Type uM} [Preorder ι]
    (G : ι → Type u) [∀ i, CommRing (G i)]
    (φ : ∀ i j, i ≤ j → G i →+* G j)
    [DirectedSystem G (fun i j h ↦ φ i j h)]
    (i : ULift.{uN} ι) (x : G i.down) :
    directLimit_uliftAnyRingEquiv (G := G) (φ := φ)
        (Ring.DirectLimit.of (fun j : ULift.{uN} ι ↦ G j.down)
          (fun j k h ↦ φ j.down k.down h) i x) =
      Ring.DirectLimit.of G (fun j k h ↦ φ j k h) i.down x := by
  -- Proof comment: the forward map of the equivalence is the index-forgetting direct-limit map.
  exact directLimit_uliftAnyToOriginal_of (G := G) (φ := φ) i x

namespace DirectedLocalHomApproximation

/-- Helper for Chap10 Lemma 10 127 13: the `ULift`-reindexed approximation inherits the original
colimit square on stage generators. -/
theorem reindexULiftAny_colimit_comm {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] {f : R →+* S}
    (A : DirectedLocalHomApproximation.{u, v, uM} f) :
    ((directLimit_uliftAnyRingEquiv (G := A.SStage) (φ := A.targetMap)).trans
          A.targetColimit).toRingHom.comp
        (Ring.DirectLimit.map (fun i : ULift.{uN} A.Λ ↦ A.stageMap i.down)
          (fun _ _ h ↦ A.comm h)) =
      f.comp
        ((directLimit_uliftAnyRingEquiv (G := A.RStage) (φ := A.map)).trans
          A.colimitIso).toRingHom := by
  apply Ring.DirectLimit.hom_ext
  intro i
  ext x
  have hA :=
    congrArg
      (fun g : Ring.DirectLimit A.RStage (fun j k h ↦ A.map j k h) →+* S =>
        g (Ring.DirectLimit.of A.RStage (fun j k h ↦ A.map j k h) i.down x))
      A.colimit_comm
  -- Proof comment: after collapsing the lifted direct limits to the original direct limits, this
  -- is exactly the original colimit square of `A`.
  simpa [RingHom.comp_apply] using hA

/-- Helper for Chap10 Lemma 10 127 13: reindex an approximation by `ULift` into any requested
index universe. -/
noncomputable def reindexULiftAny {R : Type u} {S : Type v}
    [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S] {f : R →+* S}
    (A : DirectedLocalHomApproximation.{u, v, uM} f) :
    DirectedLocalHomApproximation.{u, v, max uM uN} f :=
  { Λ := ULift.{uN} A.Λ
    instPreorder := inferInstance
    instNonempty := inferInstance
    instDirectedOrder := inferInstance
    RStage := fun i ↦ A.RStage i.down
    instCommRingRStage := fun i ↦ A.instCommRingRStage i.down
    map := fun i j h ↦ A.map i.down j.down h
    instDirectedSystemRStage := uliftAny_directedSystem A.RStage A.map
    colimitIso := (directLimit_uliftAnyRingEquiv (G := A.RStage) (φ := A.map)).trans
      A.colimitIso
    instIsLocalRingRStage := fun i ↦ A.instIsLocalRingRStage i.down
    map_isLocalHom := fun i j h ↦ A.map_isLocalHom i.down j.down h
    SStage := fun i ↦ A.SStage i.down
    instCommRingSStage := fun i ↦ A.instCommRingSStage i.down
    instIsLocalRingSStage := fun i ↦ A.instIsLocalRingSStage i.down
    stageMap := fun i ↦ A.stageMap i.down
    stageMap_isLocalHom := fun i ↦ A.stageMap_isLocalHom i.down
    targetMap := fun i j h ↦ A.targetMap i.down j.down h
    targetMap_isLocalHom := fun i j h ↦ A.targetMap_isLocalHom i.down j.down h
    instDirectedSystemTarget := uliftAny_directedSystem A.SStage A.targetMap
    comm := fun {_ _} h ↦ A.comm h
    targetColimit := (directLimit_uliftAnyRingEquiv (G := A.SStage) (φ := A.targetMap)).trans
      A.targetColimit
    colimit_comm := reindexULiftAny_colimit_comm A
    source_essFiniteType := fun i ↦ A.source_essFiniteType i.down
    target_essFiniteType := fun i ↦ A.target_essFiniteType i.down }

end DirectedLocalHomApproximation

-- source stages are essentially of finite type over `ℤ` and whose target stages are essentially
-- of finite type over the source stages. Then descend a finite presentation matrix for `M` to a
-- sufficiently large target stage, define the stage modules by cokernels of the descended
-- matrices, and use finite presentation to obtain the base-change isomorphisms between stages and
-- after passage to the colimit.

end
