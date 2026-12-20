/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Stream.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Product sigma-algebras and coordinate maps

The one-sided shift, finite coordinate projections, and extensions by default
coordinates are measurable. The module also relates restrictions and extensions
on subsystems to measurable reindexing of finite tuples.

Preimages of coordinate generators under evaluation generate the product
sigma-algebra. In a finite product, boxes of generators suffice if each family
contains the whole coordinate space. A two-factor example shows that generation
by boxes can fail without this condition.
-/

@[expose] public section

/-- The one-sided shift on product paths is measurable because its `i`-th coordinate is
evaluation at `i + 1`. -/
theorem Stream'.measurable_tail {α : Type*} [MeasurableSpace α] :
    Measurable (α := ℕ → α) (β := ℕ → α) Stream'.tail :=
  Measurable.of_eval
    fun i ↦ measurable_pi_apply (i + 1)

namespace MeasureTheory

universe u v

variable {I : Type u} {E : Type v}

/-- The projection of a path in `I → E` to the finite tuple of coordinates selected by `j`. -/
def finiteCoordinateProjection {n : ℕ} (j : Π _ : Finset.Iic n, I) :
    (I → E) → Π _ : Finset.Iic n, E :=
  fun ω k ↦ ω (j k)

variable [MeasurableSpace E] in
/-- The projection to a finite tuple of coordinates is measurable. -/
theorem measurable_finiteCoordinateProjection {n : ℕ} (j : Π _ : Finset.Iic n, I) :
    Measurable (finiteCoordinateProjection j : (I → E) → Π _ : Finset.Iic n, E) := by
  -- Proof comment: each finite coordinate is just evaluation on the product path space.
  refine Measurable.of_eval ?_
  intro k
  exact measurable_pi_apply (j k)

/-- The projection to a `Fin`-indexed tuple evaluates a path at the selected coordinates
`times i`. -/
def finiteCoordinateProjectionFin {n : ℕ} (times : Fin (n + 1) → I) :
    (I → E) → Fin (n + 1) → E :=
  fun ω i ↦ ω (times i)

/-- At coordinate `i`, the finite projection evaluates the path at `times i`. -/
@[simp] theorem finiteCoordinateProjectionFin_apply {n : ℕ} (times : Fin (n + 1) → I)
    (ω : I → E) (i : Fin (n + 1)) :
    finiteCoordinateProjectionFin times ω i = ω (times i) :=
  rfl

variable [MeasurableSpace E] in
/-- A projection to finitely many coordinates is measurable because every component
is an evaluation map on the product path space. -/
theorem measurable_finiteCoordinateProjectionFin {n : ℕ} (times : Fin (n + 1) → I) :
    Measurable (finiteCoordinateProjectionFin times : (I → E) → Fin (n + 1) → E) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (times i)

/-- Reindexing the coordinates of a path along the sorted enumeration of `J`
recovers the restriction of the path to `J`. -/
lemma piCongrLeft_orderEmb_eq_restrict [LinearOrder I] [MeasurableSpace E]
    (J : Finset I) (y : I → E) :
    let e : Fin J.card ≃ J := (J.orderIsoOfFin rfl).toEquiv
    let t : Fin J.card → I := J.orderEmbOfFin rfl
    (MeasurableEquiv.piCongrLeft (fun _ : J ↦ E) e) (fun i ↦ y (t i)) = J.restrict y := by
  -- Proof comment: the order isomorphism `Fin J.card ≃ J` turns the sorted tuple coordinates back
  -- into the canonical finite restriction map.
  dsimp
  ext j
  obtain ⟨i, rfl⟩ := (J.orderIsoOfFin rfl).toEquiv.surjective j
  change (Equiv.piCongrLeft (fun _ : J ↦ E) (J.orderIsoOfFin rfl).toEquiv)
      (fun k ↦ y (J.orderEmbOfFin rfl k)) ((J.orderIsoOfFin rfl).toEquiv i) =
    J.restrict y ((J.orderIsoOfFin rfl).toEquiv i)
  rw [Equiv.piCongrLeft_apply_apply] <;> rfl

section CoordinateRestriction

variable {I : Type u} {Ω : I → Type v}

/-- Extend a configuration on a subsystem by default coordinates outside
that subsystem. -/
noncomputable def extendCoordinates
    (J : Set I) [DecidablePred J] [∀ i, Nonempty (Ω i)] :
    ((j : J) → Ω j) → (i : I) → Ω i :=
  fun x i ↦ if hi : J i then x ⟨i, hi⟩ else Classical.choice (inferInstance : Nonempty (Ω i))

/-- Restricting an extended configuration recovers the original
subsystem configuration. -/
lemma restrict_extendCoordinates
    (J : Set I) [DecidablePred J] [∀ i, Nonempty (Ω i)] (x : (j : J) → Ω j) :
    J.domRestrict (extendCoordinates (Ω := Ω) J x) = x := by
  -- Proof comment: on coordinates inside `J`, the extension uses the original subsystem values.
  funext j
  cases j with
  | mk i hi =>
      have hEq :
          extendCoordinates (Ω := Ω) J x i = x ⟨i, hi⟩ := by
        change
          dite (J i) (fun h => x ⟨i, h⟩)
              (fun _ => Classical.choice (inferInstance : Nonempty (Ω i))) = x ⟨i, hi⟩
        exact dite_eq_left (show J i from hi)
      change extendCoordinates (Ω := Ω) J x i = x ⟨i, hi⟩
      exact hEq

variable [∀ i, MeasurableSpace (Ω i)] in
/-- The extension map is measurable because each coordinate is either a
subsystem evaluation or a constant default value. -/
lemma measurable_extendCoordinates
    (J : Set I) [DecidablePred J] [∀ i, Nonempty (Ω i)] :
    Measurable (extendCoordinates (Ω := Ω) J) := by
  -- Proof comment: check measurability coordinatewise and split on membership in `J`.
  rw [measurable_pi_iff]
  intro i
  by_cases hi : J i
  · have hEq :
        (fun x : ((j : J) → Ω j) ↦ extendCoordinates (Ω := Ω) J x i) =
          fun x : ((j : J) → Ω j) ↦ x (⟨i, hi⟩ : J) := by
        funext x
        simp [extendCoordinates, hi]
    rw [hEq]
    exact measurable_pi_apply (a := (⟨i, hi⟩ : J))
  · have hEq :
        (fun x : ((j : J) → Ω j) ↦ extendCoordinates (Ω := Ω) J x i) =
          fun _ : ((j : J) → Ω j) ↦ Classical.choice (inferInstance : Nonempty (Ω i)) := by
        funext x
        simp [extendCoordinates, hi]
    rw [hEq]
    exact measurable_const

/-- Read a tuple indexed by the ambient image of a finite subtype support as a tuple
indexed by the original finite support. -/
def pullbackToSubtypeSupport
    {J : Set I} (L : Finset J) :
    ((k : L.map ⟨Subtype.val, Subtype.val_injective⟩) → Ω k) → ((l : L) → Ω l.1) :=
  fun x l ↦ x ⟨l.1.1, Finset.mem_map.2 ⟨l.1, l.2, rfl⟩⟩

variable [∀ i, MeasurableSpace (Ω i)] in
/-- Reindexing an ambient finite tuple by the corresponding finite subtype support is measurable. -/
lemma measurable_pullbackToSubtypeSupport
    {J : Set I} (L : Finset J) :
    Measurable (pullbackToSubtypeSupport (Ω := Ω) L) := by
  -- Proof comment: each restricted coordinate is one ambient coordinate projection on the mapped
  -- finite support.
  rw [measurable_pi_iff]
  intro l
  exact measurable_pi_apply
    (a := (⟨l.1.1, Finset.mem_map.2 ⟨l.1, l.2, rfl⟩⟩ :
      L.map ⟨Subtype.val, Subtype.val_injective⟩))

/-- Forgetting subtype wrappers identifies a finite subsystem `L` with
its ambient support `L.map Subtype.val`. -/
private noncomputable def mappedSubtypeValEquiv
    {J : Set I} (L : Finset J) :
    L ≃ L.map ⟨Subtype.val, Subtype.val_injective⟩ :=
  Equiv.ofBijective
    (fun l ↦
      (⟨l.1.1, Finset.mem_map.2 ⟨l.1, l.2, rfl⟩⟩ :
        L.map ⟨Subtype.val, Subtype.val_injective⟩))
    (by
      constructor
      · intro l₁ l₂ h
        cases l₁ with
        | mk j₁ hj₁ =>
            cases l₂ with
            | mk j₂ hj₂ =>
                simp only [Subtype.mk.injEq] at h
                have hJ : j₁ = j₂ := by
                  apply Subtype.ext
                  exact h
                subst hJ
                rfl
      · intro k
        rcases Finset.mem_map.1 k.2 with ⟨j, hj, hjk⟩
        refine ⟨⟨j, hj⟩, ?_⟩
        apply Subtype.ext
        simpa using hjk)

variable [∀ i, MeasurableSpace (Ω i)] in
/-- Tuples on a finite subtype support are measurably equivalent to
tuples on the ambient finite support obtained by forgetting the subtype wrappers. -/
@[no_expose] noncomputable def finiteSubtypeSupportMeasurableEquiv
    {J : Set I} (L : Finset J) :
    ((l : L) → Ω l.1) ≃ᵐ ((k : L.map ⟨Subtype.val, Subtype.val_injective⟩) → Ω k) :=
  -- Proof comment: `MeasurableEquiv.piCongrLeft` transports tuples along the support equivalence
  -- `mappedSubtypeValEquiv L`, whose coordinates are definitionally the same ambient indices.
  show ((l : L) → Ω ((mappedSubtypeValEquiv L l).1)) ≃ᵐ
      ((k : L.map ⟨Subtype.val, Subtype.val_injective⟩) → Ω k) from
    MeasurableEquiv.piCongrLeft
      (fun k : L.map ⟨Subtype.val, Subtype.val_injective⟩ ↦ Ω k)
      (mappedSubtypeValEquiv L)

variable [∀ i, MeasurableSpace (Ω i)] in
/-- The inverse direction of the finite-support measurable equivalence
is exactly the wrapper-forgetting map `pullbackToSubtypeSupport`. -/
lemma finiteSubtypeSupportMeasurableEquiv_symm_apply
    {J : Set I} (L : Finset J)
    (x : (k : L.map ⟨Subtype.val, Subtype.val_injective⟩) → Ω k) (l : L) :
    (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L).symm x l =
      pullbackToSubtypeSupport (Ω := Ω) L x l := by
  rfl

variable [∀ i, MeasurableSpace (Ω i)] in
/-- After extending a subsystem tuple to the ambient product, restricting
to the mapped finite support agrees with first restricting to the subtype support and then
forgetting subtype wrappers. -/
lemma finiteSubtypeSupportMeasurableEquiv_comp_restrict_extendCoordinates
    {J : Set I} [DecidablePred J] [∀ i, Nonempty (Ω i)] (L : Finset J) :
    finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L ∘ L.restrict =
      (L.map ⟨Subtype.val, Subtype.val_injective⟩).restrict ∘
        extendCoordinates (Ω := Ω) J := by
  funext x
  funext k
  rcases (mappedSubtypeValEquiv L).surjective k with ⟨l, rfl⟩
  -- Proof comment: every mapped ambient coordinate comes from a unique `l : L`, and both
  -- composites evaluate the original subsystem tuple `x` at that coordinate.
  have hleft :
      (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L)
          ((L.restrict : ((j : J) → Ω j.1) → ((l : L) → Ω l.1)) x)
          ((mappedSubtypeValEquiv L) l) =
        ((L.restrict : ((j : J) → Ω j.1) → ((l : L) → Ω l.1)) x) l := by
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (e := mappedSubtypeValEquiv L)
      (β := fun k : L.map ⟨Subtype.val, Subtype.val_injective⟩ ↦ Ω k)
      (x := (L.restrict : ((j : J) → Ω j.1) → ((l : L) → Ω l.1)) x)
      (i := l)
  rw [Function.comp_apply, Function.comp_apply, hleft]
  change x l.1 = extendCoordinates (Ω := Ω) J x l.1.1
  exact (congrFun (restrict_extendCoordinates (Ω := Ω) J x) l.1).symm

/-- Extend a finite-coordinate tuple to the ambient product by filling
the missing coordinates with default points. -/
noncomputable def extendCoordinatesFinset
    (K : Finset I) [∀ i, Nonempty (Ω i)] :
    ((k : K) → Ω k) → (i : I) → Ω i :=
  @extendCoordinates I Ω (K : Set I) (fun i ↦ @Finset.decidableMem _ (Classical.decEq I) i K) _

variable [∀ i, MeasurableSpace (Ω i)] in
/-- The finite-coordinate extension map is measurable coordinatewise. -/
lemma measurable_extendCoordinatesFinset
    (K : Finset I) [∀ i, Nonempty (Ω i)] :
    Measurable (extendCoordinatesFinset (Ω := Ω) K) :=
  @measurable_extendCoordinates I Ω _ (K : Set I)
    (fun i ↦ @Finset.decidableMem _ (Classical.decEq I) i K) _

/-- Restricting a finite-coordinate extension back to its finite base
recovers the original tuple. -/
lemma restrict_extendCoordinatesFinset
    (K : Finset I) [∀ i, Nonempty (Ω i)] (x : (k : K) → Ω k) :
    K.restrict (extendCoordinatesFinset (Ω := Ω) K x) = x :=
  @restrict_extendCoordinates I Ω (K : Set I)
    (fun i ↦ @Finset.decidableMem _ (Classical.decEq I) i K) _ x

/-- Restricting a finite-coordinate extension from `K` to a smaller
finite support `L ⊆ K` coincides with the canonical finite restriction map. -/
lemma restrict_comp_extendCoordinatesFinset
    {L K : Finset I} (hLK : L ⊆ K) [∀ i, Nonempty (Ω i)] :
    L.restrict ∘ extendCoordinatesFinset (Ω := Ω) K = Finset.restrict₂ hLK := by
  rw [← Finset.restrict₂_comp_restrict (π := Ω) hLK, Function.comp_assoc]
  have hsection : K.restrict ∘ extendCoordinatesFinset (Ω := Ω) K = id :=
    funext (restrict_extendCoordinatesFinset (Ω := Ω) K)
  rw [hsection, Function.comp_id]

/-- Finite restriction on ambient supports commutes with forgetting the
subtype wrappers on the same coordinates. -/
lemma pullbackToSubtypeSupport_comp_restrict₂
    {J : Set I} {L U : Finset J} (hLU : L ⊆ U) :
    pullbackToSubtypeSupport (Ω := Ω) L ∘
        Finset.restrict₂ (π := Ω)
          ((Finset.map_subset_map (f := (⟨Subtype.val, Subtype.val_injective⟩ : J ↪ I))).mpr hLU) =
      Finset.restrict₂ (π := fun j : J ↦ Ω j.1) hLU ∘ pullbackToSubtypeSupport (Ω := Ω) U := by
  -- Proof comment: both composites read the same coordinate of the ambient tuple indexed by the
  -- underlying element of `L`.
  funext x
  funext l
  rfl

end CoordinateRestriction

end MeasureTheory

namespace MeasurableSpace

open MeasureTheory Set

variable {I : Type*} {Ω : I → Type*} [mΩ : ∀ i, MeasurableSpace (Ω i)]
variable {E : ∀ i, Set (Set (Ω i))}

/-- Evaluation preimages of coordinate generators generate the product σ-algebra. -/
theorem generateFrom_iUnion_eval_preimage (hE : ∀ i, generateFrom (E i) = mΩ i) :
    generateFrom (⋃ i, (fun s : Set (Ω i) ↦ Function.eval i ⁻¹' s) '' E i) =
      (MeasurableSpace.pi : MeasurableSpace (∀ i, Ω i)) := by
  apply le_antisymm
  · apply generateFrom_le
    intro s hs
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.mp hs
    have ht' : MeasurableSet[mΩ i] t := hE i ▸ measurableSet_generateFrom ht
    exact ht'.preimage (measurable_pi_apply i)
  · apply iSup_le
    intro i
    rw [← hE i, comap_generateFrom]
    apply generateFrom_le
    rintro _ ⟨s, hs, rfl⟩
    exact measurableSet_generateFrom (mem_iUnion.mpr ⟨i, s, hs, rfl⟩)

/-- On a finite product, boxes of coordinate generators generate the product σ-algebra
when every coordinate family contains the whole space. -/
theorem generateFrom_pi_of_univ_mem [Finite I] (hE : ∀ i, generateFrom (E i) = mΩ i)
    (huniv : ∀ i, univ ∈ E i) :
    generateFrom (Set.pi univ '' Set.pi univ E) = MeasurableSpace.pi :=
  generateFrom_eq_pi hE fun i ↦ ⟨fun _ ↦ univ, fun _ ↦ huniv i, iUnion_const _⟩

/-- The two factors are a Boolean space and a one-point space. -/
private def boxExampleSpace : Bool → Type
  | true => Bool
  | false => PUnit

/-- The Boolean factor uses the singleton event and the one-point factor uses the empty event. -/
private def boxExampleGenerator :
    ∀ i : Bool, Set (Set (boxExampleSpace i))
  | true => {({true} : Set Bool)}
  | false => {(∅ : Set PUnit)}

/-- Each factor carries the σ-algebra generated by its designated event. -/
private abbrev boxExampleMeasurableSpace (i : Bool) :
    MeasurableSpace (boxExampleSpace i) :=
  generateFrom (boxExampleGenerator i)

/-- Every generating box is empty, while the Boolean evaluation distinguishes two paths. -/
private theorem generateFrom_boxExample_ne_pi :
    generateFrom
      ((fun A :
          ∀ j : (Finset.univ : Finset Bool), Set (boxExampleSpace j.1) ↦
            Set.pi univ A) ''
        Set.pi univ
          (fun j : (Finset.univ : Finset Bool) ↦ boxExampleGenerator j.1)) ≠
      (@MeasurableSpace.pi _ _ (fun j : (Finset.univ : Finset Bool) ↦ boxExampleMeasurableSpace j.1) :
        MeasurableSpace ((j : (Finset.univ : Finset Bool)) →
          boxExampleSpace j.1)) := by
  classical
  let J : Finset Bool := Finset.univ
  let jFalse : J := ⟨false, by simp [J]⟩
  let jTrue : J := ⟨true, by simp [J]⟩
  let G : Set (Set ((j : J) → boxExampleSpace j.1)) :=
    ((fun A : ∀ j : J, Set (boxExampleSpace j.1) ↦ Set.pi univ A) ''
      Set.pi univ (fun j : J ↦ boxExampleGenerator j.1))
  have hLeft :
      generateFrom G =
        (⊥ : MeasurableSpace ((j : J) → boxExampleSpace j.1)) := by
    refine le_antisymm ?_ bot_le
    refine MeasurableSpace.generateFrom_le ?_
    intro t ht
    rcases ht with ⟨A, hA, rfl⟩
    rw [Set.mem_pi] at hA
    have hFalse : A jFalse = ∅ := by
      have hMem : A jFalse ∈ ({∅} : Set (Set (boxExampleSpace jFalse.1))) :=
        hA jFalse (mem_univ _)
      exact Set.mem_singleton_iff.mp hMem
    -- The `false` coordinate contributes the empty section, so the whole box is empty.
    have hBox : Set.pi univ A = (∅ : Set ((j : J) → boxExampleSpace j.1)) := by
      ext x
      constructor
      · intro hx
        rw [Set.mem_empty_iff_false]
        rw [Set.mem_pi] at hx
        have hxFalse : x jFalse ∈ A jFalse := hx jFalse (mem_univ _)
        simp [hFalse] at hxFalse
      · intro hx
        simp at hx
    simp [hBox]
  let s : Set ((j : J) → boxExampleSpace j.1) :=
    Function.eval jTrue ⁻¹' ({true} : Set Bool)
  have hs_pi :
      MeasurableSet[@MeasurableSpace.pi J _ (fun j ↦ boxExampleMeasurableSpace j.1)] s := by
    have hTrue :
        MeasurableSet[boxExampleMeasurableSpace true]
          ({true} : Set Bool) := by
      exact MeasurableSpace.measurableSet_generateFrom (by exact Set.mem_singleton _)
    -- The first-coordinate singleton stays measurable in the product via the evaluation map.
    exact (@measurable_pi_apply J (fun j ↦ boxExampleSpace j.1)
      (fun j ↦ boxExampleMeasurableSpace j.1) jTrue) hTrue
  have hs_not_bot :
      ¬MeasurableSet[(⊥ : MeasurableSpace ((j : J) → boxExampleSpace j.1))] s := by
    let y : (j : J) → boxExampleSpace j.1 := fun j ↦ by
      rcases j with ⟨j, hj⟩
      cases j
      · exact PUnit.unit
      · exact false
    have hx : Function.update y jTrue true ∈ s := by
      change Function.update y jTrue true jTrue ∈ ({true} : Set (boxExampleSpace jTrue.1))
      exact Set.mem_singleton_iff.mpr (Function.update_self jTrue true y)
    have hy : y ∉ s := by
      change false ∉ ({true} : Set Bool)
      simp
    -- A set measurable for `⊥` must be either `∅` or `univ`, but this section is neither.
    rw [MeasurableSpace.measurableSet_bot_iff]
    rintro (hEmpty | hUniv)
    · have : False := by
        rw [hEmpty] at hx
        simp at hx
      exact this
    · have : y ∈ s := by
        simp [hUniv]
      exact hy this
  intro hEq
  -- The alleged equality would force the nontrivial product `σ`-algebra to collapse to `⊥`.
  have hPiBot :
      (@MeasurableSpace.pi _ _ (fun j : (Finset.univ : Finset Bool) ↦ boxExampleMeasurableSpace j.1) :
        MeasurableSpace ((j : J) → boxExampleSpace j.1)) =
        (⊥ : MeasurableSpace ((j : J) → boxExampleSpace j.1)) := by
    calc
      (@MeasurableSpace.pi _ _ (fun j : (Finset.univ : Finset Bool) ↦ boxExampleMeasurableSpace j.1) :
          MeasurableSpace ((j : J) → boxExampleSpace j.1)) =
          generateFrom G := hEq.symm
      _ = ⊥ := hLeft
  have hs_bot :
      MeasurableSet[(⊥ : MeasurableSpace ((j : J) → boxExampleSpace j.1))] s := by
    rw [← hPiBot]
    exact hs_pi
  exact hs_not_bot hs_bot

/-- Without whole-space fillers, boxes of generators can fail to generate even a finite product. -/
theorem exists_finite_generateFrom_pi_ne :
    ∃ (K : Type) (_ : Fintype K) (X : K → Type) (mX : ∀ k, MeasurableSpace (X k))
      (F : ∀ k, Set (Set (X k))),
        (∀ k, generateFrom (F k) = mX k) ∧
          generateFrom
            ((fun A : ∀ k, Set (X k) ↦ Set.pi univ A) '' Set.pi univ F) ≠
            (@MeasurableSpace.pi K X mX : MeasurableSpace ((k : K) → X k)) := by
  refine ⟨↥(Finset.univ : Finset Bool), inferInstance,
    (fun j ↦ boxExampleSpace j.1),
    (fun j ↦ boxExampleMeasurableSpace j.1),
    (fun j ↦ boxExampleGenerator j.1), ?_⟩
  dsimp [boxExampleMeasurableSpace]
  constructor
  · intro k
    rfl
  · simpa using generateFrom_boxExample_ne_pi

end MeasurableSpace
