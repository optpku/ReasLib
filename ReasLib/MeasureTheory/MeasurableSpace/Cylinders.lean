/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.SetAlgebra
public import ReasLib.MeasureTheory.MeasurableSpace.Pi
public import ReasLib.Set.FamilyClosure

/-!
# Cylinders in product measurable spaces

Rectangular cylinders with finite bases generate the product σ-algebra when
their coordinate families generate the factor σ-algebras. Finite unions of
measurable rectangular cylinders form a set algebra. The module gives a
measure uniqueness criterion using such unions and a cylinder cover of finite
mass. It also shows that each product-measurable event, or countable family of
such events, can be pulled back from a common countable subproduct.
-/

@[expose] public section

open Set

namespace MeasureTheory

universe u v

variable {ι : Type u} {Ω : ι → Type v}

/-- The rectangular cylinder sets with finite base `J` whose coordinate sets
belong to the prescribed subclasses `ℰ i`. -/
def squareCylindersWithBase (ℰ : ∀ i, Set (Set (Ω i))) (J : Finset ι) :
    Set (Set (∀ i, Ω i)) :=
  (fun A : ∀ j : J, Set (Ω j) ↦ cylinder J (Set.pi univ A)) ''
    Set.pi univ (fun j : J ↦ ℰ j.1)

/-- Finite unions of rectangular cylinder sets whose coordinates are chosen from the
subclasses `ℰ i`. The empty union is allowed. -/
def finiteUnionSquareCylinders (ℰ : ∀ i, Set (Set (Ω i))) :
    Set (Set (∀ i, Ω i)) :=
  {s |
    ∃ S : Finset (Set (∀ i, Ω i)),
      (S : Set (Set (∀ i, Ω i))) ⊆ squareCylinders ℰ ∧
        s = ⋃₀ (S : Set (Set (∀ i, Ω i)))}

/-- Membership in `finiteUnionSquareCylinders ℰ` is equivalent to being the union
of a finite family of members of `MeasureTheory.squareCylinders ℰ`. -/
theorem mem_finiteUnionSquareCylinders_iff
    (ℰ : ∀ i, Set (Set (Ω i))) {s : Set (∀ i, Ω i)} :
    s ∈ finiteUnionSquareCylinders ℰ ↔
      ∃ S : Finset (Set (∀ i, Ω i)),
        (S : Set (Set (∀ i, Ω i))) ⊆ squareCylinders ℰ ∧
          s = ⋃₀ (S : Set (Set (∀ i, Ω i))) := by
  rfl

/-- The intersection of two rectangular cylinders belongs to the family over the union of
their bases when the coordinate sets are admissible on each base and their intersections
are admissible at every shared coordinate. -/
theorem inter_mem_squareCylindersWithBase_union [DecidableEq ι]
    (ℰ : ∀ i, Set (Set (Ω i))) {J₁ J₂ : Finset ι}
    (A₁ : ∀ j : J₁, Set (Ω j)) (A₂ : ∀ j : J₂, Set (Ω j))
    (hA₁ : ∀ j : J₁, A₁ j ∈ ℰ j.1) (hA₂ : ∀ j : J₂, A₂ j ∈ ℰ j.1)
    (hOverlap : ∀ i (hi₁ : i ∈ J₁) (hi₂ : i ∈ J₂),
      A₁ ⟨i, hi₁⟩ ∩ A₂ ⟨i, hi₂⟩ ∈ ℰ i) :
    cylinder J₁ (pi univ A₁) ∩ cylinder J₂ (pi univ A₂) ∈
      squareCylindersWithBase ℰ (J₁ ∪ J₂) := by
  let K : Finset ι := J₁ ∪ J₂
  let B : ∀ j : K, Set (Ω j.1) := fun j ↦
    if hj₁ : j.1 ∈ J₁ then
      if hj₂ : j.1 ∈ J₂ then
        A₁ ⟨j.1, hj₁⟩ ∩ A₂ ⟨j.1, hj₂⟩
      else
        A₁ ⟨j.1, hj₁⟩
    else
      A₂ ⟨j.1, by
        have hjK : j.1 ∈ K := j.2
        simpa [K] using (Finset.mem_union.mp hjK).resolve_left hj₁⟩
  have hB : B ∈ pi univ (fun j : K ↦ ℰ j.1) := by
    rw [mem_pi]
    intro j _
    dsimp [B]
    by_cases hj₁ : j.1 ∈ J₁
    · by_cases hj₂ : j.1 ∈ J₂
      · simpa [B, hj₁, hj₂] using
          hOverlap j.1 hj₁ hj₂
      · simpa [hj₁, hj₂] using hA₁ ⟨j.1, hj₁⟩
    ·
      have hj₂ : j.1 ∈ J₂ := by
        have hjK : j.1 ∈ K := j.2
        simpa [K] using (Finset.mem_union.mp hjK).resolve_left hj₁
      simpa [hj₁, hj₂] using hA₂ ⟨j.1, hj₂⟩
  refine ⟨B, hB, ?_⟩
  ext y
  change y ∈ cylinder K (pi univ B) ↔
    y ∈ cylinder J₁ (pi univ A₁) ∩ cylinder J₂ (pi univ A₂)
  constructor
  · intro hy
    rw [mem_cylinder, mem_pi] at hy
    rw [mem_inter_iff, mem_cylinder, mem_cylinder, mem_pi, mem_pi]
    refine ⟨?_, ?_⟩
    · intro j _
      have hyj := hy ⟨j.1, Finset.mem_union.mpr <| Or.inl j.2⟩ (mem_univ _)
      by_cases hj₂ : j.1 ∈ J₂
      ·
        have hyj' : y j.1 ∈ A₁ j ∩ A₂ ⟨j.1, hj₂⟩ := by
          simpa [B, K, j.2, hj₂] using hyj
        exact hyj'.1
      · simpa [B, K, j.2, hj₂] using hyj
    · intro j _
      have hyj := hy ⟨j.1, Finset.mem_union.mpr <| Or.inr j.2⟩ (mem_univ _)
      by_cases hj₁ : j.1 ∈ J₁
      ·
        have hyj' : y j.1 ∈ A₁ ⟨j.1, hj₁⟩ ∩ A₂ j := by
          simpa [B, K, hj₁, j.2] using hyj
        exact hyj'.2
      · simpa [B, K, hj₁, j.2] using hyj
  · intro hy
    rw [mem_cylinder, mem_pi]
    rw [mem_inter_iff, mem_cylinder, mem_cylinder, mem_pi, mem_pi] at hy
    intro j _
    dsimp [B]
    by_cases hj₁ : j.1 ∈ J₁
    · have hy₁ : y j.1 ∈ A₁ ⟨j.1, hj₁⟩ := hy.1 ⟨j.1, hj₁⟩ (mem_univ _)
      by_cases hj₂ : j.1 ∈ J₂
      ·
        have hy₂ : y j.1 ∈ A₂ ⟨j.1, hj₂⟩ := hy.2 ⟨j.1, hj₂⟩ (mem_univ _)
        simpa [B, K, hj₁, hj₂] using And.intro hy₁ hy₂
      · simpa [hj₁, hj₂] using hy₁
    ·
      have hj₂ : j.1 ∈ J₂ := by
        have hjK : j.1 ∈ K := j.2
        simpa [K] using (Finset.mem_union.mp hjK).resolve_left hj₁
      simpa [hj₁, hj₂] using hy.2 ⟨j.1, hj₂⟩ (mem_univ _)

/-- If every coordinate family `ℰ i` is closed under binary intersections, then the
rectangular cylinders with coordinate sets in `ℰ` and arbitrary finite bases are closed
under binary intersections. -/
theorem infClosed_iUnion_squareCylindersWithBase
    (ℰ : ∀ i, Set (Set (Ω i))) (hℰ : ∀ i, InfClosed (ℰ i)) :
    InfClosed (⋃ J : Finset ι, squareCylindersWithBase ℰ J) := by
  classical
  intro s hs t ht
  change s ∩ t ∈ (⋃ J : Finset ι, squareCylindersWithBase ℰ J)
  rw [mem_iUnion] at hs ht ⊢
  rcases hs with ⟨J₁, A₁, hA₁, rfl⟩
  rcases ht with ⟨J₂, A₂, hA₂, rfl⟩
  have h₁ : ∀ j : J₁, A₁ j ∈ ℰ j.1 := fun j ↦ mem_pi.mp hA₁ j (mem_univ j)
  have h₂ : ∀ j : J₂, A₂ j ∈ ℰ j.1 := fun j ↦ mem_pi.mp hA₂ j (mem_univ j)
  exact ⟨J₁ ∪ J₂, inter_mem_squareCylindersWithBase_union ℰ A₁ A₂ h₁ h₂
    (fun i hi₁ hi₂ ↦ hℰ i (h₁ ⟨i, hi₁⟩) (h₂ ⟨i, hi₂⟩))⟩

/-- If every coordinate family `ℰ i` is closed under binary intersections, then the
rectangular cylinders with coordinate sets in `ℰ` and arbitrary finite bases form a π-system. -/
theorem isPiSystem_iUnion_squareCylindersWithBase
    (ℰ : ∀ i, Set (Set (Ω i))) (hℰ : ∀ i, InfClosed (ℰ i)) :
    IsPiSystem (⋃ J : Finset ι, squareCylindersWithBase ℰ J) :=
  InfClosed.isPiSystem (infClosed_iUnion_squareCylindersWithBase ℰ hℰ)

section Measurable

variable [∀ i, MeasurableSpace (Ω i)]

/-- The cylinder sets with finite base `J`, i.e. preimages `X_J ⁻¹' A` of
measurable sets in the finite product over `J`. -/
def measurableCylindersWithBase (J : Finset ι) : Set (Set (∀ i, Ω i)) :=
  cylinder J '' {A : Set ((j : J) → Ω j) | MeasurableSet A}

/-- Membership in `measurableCylindersWithBase J` means that the set is a cylinder over `J` with a
measurable base. -/
theorem mem_measurableCylindersWithBase_iff {J : Finset ι} {s : Set (∀ i, Ω i)} :
    s ∈ measurableCylindersWithBase J ↔
      ∃ A : Set ((j : J) → Ω j), MeasurableSet A ∧ s = cylinder J A := by
  simp [measurableCylindersWithBase, eq_comm]

/-- The rectangular cylinder sets with finite base `J` and measurable coordinate sections. -/
def measurableSquareCylindersWithBase (J : Finset ι) : Set (Set (∀ i, Ω i)) :=
  squareCylindersWithBase (fun i ↦ {s : Set (Ω i) | MeasurableSet s}) J

/-- Finite unions of rectangular cylinder sets with measurable coordinate sections. -/
def finiteUnionMeasurableSquareCylinders : Set (Set (∀ i, Ω i)) :=
  finiteUnionSquareCylinders (fun i ↦ {s : Set (Ω i) | MeasurableSet s})

/-- Membership in `finiteUnionMeasurableSquareCylinders` is given by a finite family of rectangular
cylinder sets whose union is the target set. -/
theorem mem_finiteUnionMeasurableSquareCylinders_iff {s : Set (∀ i, Ω i)} :
    s ∈ finiteUnionMeasurableSquareCylinders ↔
      ∃ S : Finset (Set (∀ i, Ω i)),
        (S : Set (Set (∀ i, Ω i))) ⊆
          squareCylinders (fun i ↦ {t : Set (Ω i) | MeasurableSet t}) ∧
          s = ⋃₀ (S : Set (Set (∀ i, Ω i))) := by
  rfl

/-- If each `ℰ i` consists of measurable sets, then every `ℰ`-rectangular cylinder with base `J`
is an ordinary rectangular cylinder with the same base. -/
theorem squareCylindersWithBase_subset_measurable
    (ℰ : ∀ i, Set (Set (Ω i))) (hℰ : ∀ i, ℰ i ⊆ {s : Set (Ω i) | MeasurableSet s})
    (J : Finset ι) :
    squareCylindersWithBase ℰ J ⊆ measurableSquareCylindersWithBase J := by
  intro s hs
  rcases hs with ⟨A, hA, rfl⟩
  refine ⟨A, ?_, rfl⟩
  exact Set.mem_pi.mpr fun j hj ↦ hℰ j.1 (Set.mem_pi.mp hA j hj)

/-- If each `ℰ i` consists of measurable sets, then every `ℰ`-rectangular cylinder belongs to the
full family of rectangular cylinders. -/
theorem squareCylinders_subset_measurable
    (ℰ : ∀ i, Set (Set (Ω i))) (hℰ : ∀ i, ℰ i ⊆ {s : Set (Ω i) | MeasurableSet s}) :
    squareCylinders ℰ ⊆
      squareCylinders (fun i ↦ {s : Set (Ω i) | MeasurableSet s}) := by
  intro s hs
  rcases hs with ⟨J, A, hA, rfl⟩
  refine ⟨J, A, ?_, rfl⟩
  exact Set.mem_pi.mpr fun i hi ↦ hℰ i (Set.mem_pi.mp hA i hi)

/-- The cylinder-event `σ`-algebra on `J` is the pullback of the restricted product
`σ`-algebra along the canonical restriction map. -/
lemma cylinderEvents_eq_comap_restrict (J : Set ι) :
    cylinderEvents J =
      MeasurableSpace.comap (domRestrict J)
        (MeasurableSpace.pi : MeasurableSpace ((j : J) → Ω j)) := by
  refine le_antisymm ?_ (measurable_restrict_cylinderEvents J).comap_le
  rw [MeasureTheory.cylinderEvents]
  refine iSup_le fun i ↦ iSup_le fun hi ↦ ?_
  have hrestrict :
      Measurable[MeasurableSpace.comap (domRestrict J)
        (MeasurableSpace.pi : MeasurableSpace ((j : J) → Ω j))] (domRestrict J) :=
    measurable_iff_comap_le.mpr le_rfl
  exact ((measurable_pi_apply ⟨i, hi⟩).comp hrestrict).comap_le

/-- The measurable sets of the cylinder-event σ-algebra on `J` are precisely the preimages
of measurable sets under restriction to `J`. -/
lemma measurableSets_cylinderEvents_eq_restrict_preimages (J : Set ι) :
    {s : Set ((i : ι) → Ω i) | MeasurableSet[cylinderEvents J] s} =
      {s | ∃ A : Set ((j : J) → Ω j), MeasurableSet A ∧ s = domRestrict J ⁻¹' A} := by
  ext s
  rw [cylinderEvents_eq_comap_restrict, mem_ofPred_eq, mem_ofPred_eq]
  simp [MeasurableSpace.measurableSet_comap, eq_comm]

/-- A set in a dependent product is measurable exactly when it belongs to the cylinder
σ-algebra generated by some countable set of coordinates. -/
theorem measurableSet_pi_iff_exists_countable_cylinderEvents {s : Set ((i : ι) → Ω i)} :
    MeasurableSet s ↔ ∃ J : Set ι, J.Countable ∧ MeasurableSet[cylinderEvents J] s := by
  classical
  let mCount : MeasurableSpace ((i : ι) → Ω i) := {
    MeasurableSet' s := ∃ J : Set ι, J.Countable ∧ MeasurableSet[cylinderEvents J] s
    measurableSet_empty := ⟨∅, countable_empty, by simp⟩
    measurableSet_compl := by
      rintro s ⟨J, hJ, hs⟩
      exact ⟨J, hJ, hs.compl⟩
    measurableSet_iUnion := by
      intro f hf
      choose J hJ hmeas using hf
      exact ⟨⋃ n, J n, countable_iUnion hJ,
        MeasurableSet.iUnion fun n ↦ (cylinderEvents_mono (subset_iUnion J n)) _ (hmeas n)⟩ }
  -- A finite rectangle is measurable in the cylinder σ-algebra of its own base.
  have hpi : MeasurableSpace.pi ≤ mCount := by
    rw [← generateFrom_squareCylinders, MeasurableSpace.generateFrom_le_iff]
    rintro s ⟨J, t, ht, rfl⟩
    simp only [mem_univ_pi, mem_ofPred_eq] at ht
    refine ⟨(J : Set ι), J.countable_toSet, ?_⟩
    rw [Set.pi_def]
    exact MeasurableSet.biInter J.countable_toSet fun i hi ↦
      (ht i).preimage (measurable_cylinderEvent_apply hi)
  constructor
  · exact hpi s
  · rintro ⟨J, _, hs⟩
    exact cylinderEvents_le_pi s hs

/-- The measurable sets of a dependent product form the union of the measurable-set families
of the cylinder σ-algebras over all countable sets of coordinates. -/
theorem measurableSets_pi_eq_iUnion_cylinderEvents :
    {s : Set ((i : ι) → Ω i) | MeasurableSet s} =
      ⋃ J : {J : Set ι // J.Countable},
        {s : Set ((i : ι) → Ω i) | MeasurableSet[cylinderEvents (J : Set ι)] s} := by
  ext s
  rw [mem_ofPred_eq, Set.mem_iUnion, measurableSet_pi_iff_exists_countable_cylinderEvents]
  exact ⟨fun ⟨J, hJ, hs⟩ ↦ ⟨⟨J, hJ⟩, hs⟩, fun ⟨J, hs⟩ ↦ ⟨J, J.property, hs⟩⟩

private theorem mem_finiteUnion_of_mem_measurableSquareCylinders
    {s : Set ((i : ι) → Ω i)}
    (hs : s ∈ squareCylinders (fun i ↦ {t : Set (Ω i) | MeasurableSet t})) :
    s ∈ (finiteUnionMeasurableSquareCylinders : Set (Set ((i : ι) → Ω i))) := by
  refine (mem_finiteUnionMeasurableSquareCylinders_iff).2 ?_
  refine ⟨{s}, ?_, by simp⟩
  intro t ht
  simpa [Finset.mem_singleton.mp ht] using hs

private theorem inter_mem_measurableSquareCylinders
    {s t : Set ((i : ι) → Ω i)}
    (hs : s ∈ squareCylinders (fun i ↦ {u : Set (Ω i) | MeasurableSet u}))
    (ht : t ∈ squareCylinders (fun i ↦ {u : Set (Ω i) | MeasurableSet u})) :
    s ∩ t ∈ squareCylinders (fun i ↦ {u : Set (Ω i) | MeasurableSet u}) := by
  rcases hs with ⟨s₁, t₁, h₁, rfl⟩
  rcases ht with ⟨s₂, t₂, h₂, rfl⟩
  classical
  let t₁' := s₁.piecewise t₁ (fun i ↦ univ)
  let t₂' := s₂.piecewise t₂ (fun i ↦ univ)
  have h1 : ∀ i ∈ (s₁ : Set ι), t₁ i = t₁' i :=
    fun i hi ↦ (Finset.piecewise_eq_of_mem _ _ _ hi).symm
  have h1' : ∀ i ∉ (s₁ : Set ι), t₁' i = univ :=
    fun i hi ↦ Finset.piecewise_eq_of_notMem _ _ _ hi
  have h2 : ∀ i ∈ (s₂ : Set ι), t₂ i = t₂' i :=
    fun i hi ↦ (Finset.piecewise_eq_of_mem _ _ _ hi).symm
  have h2' : ∀ i ∉ (s₂ : Set ι), t₂' i = univ :=
    fun i hi ↦ Finset.piecewise_eq_of_notMem _ _ _ hi
  rw [Set.pi_congr rfl h1, Set.pi_congr rfl h2, ← union_pi_inter h1' h2']
  refine ⟨s₁ ∪ s₂, fun i ↦ t₁' i ∩ t₂' i, ?_, ?_⟩
  · rw [Set.mem_pi]
    intro i _
    refine MeasurableSet.inter ?_ ?_
    · by_cases hi₁ : i ∈ s₁
      · rw [← h1 i hi₁]
        exact h₁ i (by simp)
      · rw [h1' i hi₁]
        exact MeasurableSet.univ
    · by_cases hi₂ : i ∈ s₂
      · rw [← h2 i hi₂]
        exact h₂ i (by simp)
      · rw [h2' i hi₂]
        exact MeasurableSet.univ
  · rw [Finset.coe_union]

omit [∀ i, MeasurableSpace (Ω i)] in
private theorem sUnion_image_product_inter (S T : Finset (Set ((i : ι) → Ω i))) :
    ⋃₀ (((S.product T).image fun p ↦ p.1 ∩ p.2) : Set (Set ((i : ι) → Ω i))) =
      ⋃₀ (S : Set (Set ((i : ι) → Ω i))) ∩ ⋃₀ (T : Set (Set ((i : ι) → Ω i))) := by
  classical
  ext x
  simp only [Finset.product_eq_sprod, Finset.coe_image, Finset.coe_product, image_prod,
    sUnion_image2, SetLike.mem_coe, mem_iUnion, mem_inter_iff, exists_and_left, exists_prop,
    mem_sUnion]
  constructor
  · rintro ⟨s, hxs, hs, t, ht, hxt⟩
    exact ⟨⟨s, hs, hxs⟩, ⟨t, ht, hxt⟩⟩
  · rintro ⟨⟨s, hs, hxs⟩, ⟨t, ht, hxt⟩⟩
    exact ⟨s, hxs, hs, t, ht, hxt⟩

private theorem inter_mem_finiteUnionMeasurableSquareCylinders
    {s t : Set ((i : ι) → Ω i)}
    (hs : s ∈ (finiteUnionMeasurableSquareCylinders : Set (Set ((i : ι) → Ω i))))
    (ht : t ∈ (finiteUnionMeasurableSquareCylinders : Set (Set ((i : ι) → Ω i)))) :
    s ∩ t ∈ (finiteUnionMeasurableSquareCylinders : Set (Set ((i : ι) → Ω i))) := by
  classical
  rcases (mem_finiteUnionMeasurableSquareCylinders_iff).1 hs with ⟨S, hS, rfl⟩
  rcases (mem_finiteUnionMeasurableSquareCylinders_iff).1 ht with ⟨T, hT, rfl⟩
  refine (mem_finiteUnionMeasurableSquareCylinders_iff).2 ?_
  refine ⟨(S.product T).image (fun p ↦ p.1 ∩ p.2), ?_, ?_⟩
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_image] at hu
    rcases hu with ⟨p, hp, rfl⟩
    have hp' : p.1 ∈ S ∧ p.2 ∈ T := by
      simpa [Finset.mem_product] using hp
    exact inter_mem_measurableSquareCylinders (hS hp'.1) (hT hp'.2)
  · rw [sUnion_image_product_inter]

private theorem compl_mem_finiteUnion_of_mem_measurableSquareCylinders
    {s : Set ((i : ι) → Ω i)}
    (hs : s ∈ squareCylinders (fun i ↦ {t : Set (Ω i) | MeasurableSet t})) :
    sᶜ ∈ (finiteUnionMeasurableSquareCylinders : Set (Set ((i : ι) → Ω i))) := by
  classical
  rcases hs with ⟨J, A, hA, rfl⟩
  refine (mem_finiteUnionMeasurableSquareCylinders_iff).2 ?_
  refine ⟨J.image (fun j ↦ (J : Set ι).pi (fun k ↦ if k = j then (A k)ᶜ else univ)), ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_image] at ht
    rcases ht with ⟨j, hj, rfl⟩
    refine ⟨J, fun k ↦ if k = j then (A k)ᶜ else univ, ?_, rfl⟩
    rw [Set.mem_pi] at hA ⊢
    intro i _
    have hAi : MeasurableSet (A i) := by
      simpa using hA i (by simp)
    by_cases hij : i = j
    · simp [hij, hAi]
    · simp [hij]
  · ext x
    simp only [mem_compl_iff, mem_pi, SetLike.mem_coe, not_forall, Finset.coe_image, sUnion_image,
      mem_iUnion, mem_ite_univ_right, exists_prop]
    constructor
    · rintro ⟨j, hj, hxj⟩
      exact ⟨j, hj, fun i hi hij ↦ by subst hij; simpa using hxj⟩
    · rintro ⟨j, hj, hxj⟩
      exact ⟨j, hj, hxj j hj rfl⟩

private theorem compl_sUnion_mem_finiteUnionMeasurableSquareCylinders
    (S : Finset (Set ((i : ι) → Ω i)))
    (hS : (S : Set (Set ((i : ι) → Ω i))) ⊆
      squareCylinders (fun i ↦ {t : Set (Ω i) | MeasurableSet t})) :
    (⋃₀ (S : Set (Set ((i : ι) → Ω i))))ᶜ ∈
      (finiteUnionMeasurableSquareCylinders : Set (Set ((i : ι) → Ω i))) := by
  classical
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro hS
    have huniv : (univ : Set ((i : ι) → Ω i)) ∈
        squareCylinders (fun i ↦ {t : Set (Ω i) | MeasurableSet t}) := by
      refine ⟨∅, fun i ↦ univ, ?_, by simp⟩
      simp [Set.mem_pi]
    simpa using mem_finiteUnion_of_mem_measurableSquareCylinders huniv
  · intro s S hsS ih hS
    have hs : s ∈ squareCylinders (fun i ↦ {t : Set (Ω i) | MeasurableSet t}) := by
      exact hS (by simp)
    have hS' : (S : Set (Set ((i : ι) → Ω i))) ⊆
        squareCylinders (fun i ↦ {t : Set (Ω i) | MeasurableSet t}) := by
      intro t ht
      exact hS (by simp [ht])
    rw [Finset.coe_insert, sUnion_insert, compl_union]
    exact inter_mem_finiteUnionMeasurableSquareCylinders
      (compl_mem_finiteUnion_of_mem_measurableSquareCylinders hs) (ih hS')

/-- Finite unions of measurable rectangular cylinders form an algebra of sets. -/
lemma isSetAlgebra_finiteUnionMeasurableSquareCylinders :
    IsSetAlgebra (finiteUnionMeasurableSquareCylinders : Set (Set ((i : ι) → Ω i))) where
  empty_mem := by
    refine (mem_finiteUnionMeasurableSquareCylinders_iff).2 ?_
    exact ⟨∅, by simp, by simp⟩
  compl_mem s hs := by
    rcases (mem_finiteUnionMeasurableSquareCylinders_iff).1 hs with ⟨S, hS, rfl⟩
    exact compl_sUnion_mem_finiteUnionMeasurableSquareCylinders S hS
  union_mem s t hs ht := by
    rcases (mem_finiteUnionMeasurableSquareCylinders_iff).1 hs with ⟨S, hS, rfl⟩
    rcases (mem_finiteUnionMeasurableSquareCylinders_iff).1 ht with ⟨T, hT, rfl⟩
    refine (mem_finiteUnionMeasurableSquareCylinders_iff).2 ⟨S ∪ T, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_union.mp hu with hu | hu
      · exact hS hu
      · exact hT hu
    · rw [Finset.coe_union, sUnion_union]

end Measurable

open MeasurableSpace

variable {E : ∀ i, Set (Set (Ω i))}

/-- Finite-base rectangular cylinders form a π-system if each coordinate family is a π-system. -/
theorem isPiSystem_iUnion_squareCylindersWithBase_of_isPiSystem
    (hE : ∀ i, IsPiSystem (E i)) :
    IsPiSystem (⋃ J : Finset ι, squareCylindersWithBase E J) := by
  classical
  intro s hs t ht hst
  obtain ⟨J, A, hA, rfl⟩ := mem_iUnion.mp hs
  obtain ⟨K, B, hB, rfl⟩ := mem_iUnion.mp ht
  obtain ⟨x, hx, hy⟩ := hst
  rw [mem_cylinder, mem_pi] at hx hy
  have ha := fun j ↦ mem_pi.mp hA j (mem_univ j)
  have hb := fun j ↦ mem_pi.mp hB j (mem_univ j)
  apply mem_iUnion.mpr
  refine ⟨J ∪ K, inter_mem_squareCylindersWithBase_union E A B ha hb ?_⟩
  intro i hi hk
  exact hE i _ (ha ⟨i, hi⟩) _ (hb ⟨i, hk⟩)
    ⟨x i, hx ⟨i, hi⟩ (mem_univ _), hy ⟨i, hk⟩ (mem_univ _)⟩

/-- A square cylinder over the finite base `J` is exactly the
corresponding restricted cylinder whose coordinates are indexed by `J`. -/
theorem pi_finset_eq_cylinder (J : Finset ι) (A : ∀ i, Set (Ω i)) :
    ((J : Set ι).pi A) = cylinder J (Set.pi univ (fun j : J ↦ A j.1)) := by
  -- Unpack both sides to the same coordinatewise membership condition.
  ext x
  simp [MeasureTheory.mem_cylinder, Set.mem_pi]

/-- Every square cylinder already belongs to the union of restricted
finite-base cylinder families. -/
theorem squareCylinders_subset_iUnion_squareCylindersWithBase :
    squareCylinders E ⊆ ⋃ J : Finset ι, squareCylindersWithBase E J := by
  intro s hs
  rcases hs with ⟨J, A, hA, rfl⟩
  have hA' : ∀ i, A i ∈ E i := by
    simpa [Set.mem_pi] using hA
  refine Set.mem_iUnion.mpr ⟨J, ?_⟩
  refine ⟨(fun j : J ↦ A j.1), ?_, ?_⟩
  · -- Restrict the total coordinate family to the chosen finite base.
    rw [Set.mem_pi]
    intro j _
    exact hA' j.1
  · -- The two cylinder presentations are definitionally the same set.
    exact (pi_finset_eq_cylinder J A).symm

/-- The empty set is a trivial finite union of restricted cylinders. -/
theorem empty_mem_finiteUnionSquareCylinders :
    (∅ : Set ((i : ι) → Ω i)) ∈ finiteUnionSquareCylinders E := by
  -- Use the empty finite family as the witness.
  rw [mem_finiteUnionSquareCylinders_iff E]
  refine ⟨∅, ?_, by simp⟩
  simp

/-- Every square cylinder is a singleton finite union of restricted
cylinders. -/
theorem mem_finiteUnionSquareCylinders_of_mem_squareCylinders
    {s : Set ((i : ι) → Ω i)}
    (hs : s ∈ squareCylinders E) :
    s ∈ finiteUnionSquareCylinders E := by
  -- A square cylinder is a finite union with one summand.
  rw [mem_finiteUnionSquareCylinders_iff E]
  refine ⟨{s}, ?_, by simp⟩
  intro t ht
  have hts : t = s := by simpa using ht
  subst hts
  exact hs

/-- A nonempty intersection of a restricted finite-base cylinder with a
square cylinder is itself a square cylinder. -/
theorem inter_mem_squareCylinders_of_mem_withBase
    (hE_pi : ∀ i, IsPiSystem (E i))
    {J : Finset ι} {s t : Set ((i : ι) → Ω i)}
    (hs : s ∈ squareCylindersWithBase E J)
    (ht : t ∈ squareCylinders E)
    (hst : (s ∩ t).Nonempty) :
    s ∩ t ∈ squareCylinders E := by
  classical
  rcases hs with ⟨A, hA, rfl⟩
  rcases ht with ⟨K, B, hB, rfl⟩
  have hA' : ∀ j : J, A j ∈ E j.1 := by
    simpa [Set.mem_pi] using hA
  have hB' : ∀ i, B i ∈ E i := by
    simpa [Set.mem_pi] using hB
  obtain ⟨x, hx⟩ := hst
  have hx₁ : x ∈ cylinder J (Set.pi univ A) := hx.1
  have hx₂ : x ∈ (K : Set ι).pi B := hx.2
  rw [MeasureTheory.mem_cylinder, Set.mem_pi] at hx₁
  rw [Set.mem_pi] at hx₂
  let L : Finset ι := J ∪ K
  let C : ∀ i, Set (Ω i) := fun i ↦
    if hiK : i ∈ K then
      if hiJ : i ∈ J then
        A ⟨i, hiJ⟩ ∩ B i
      else
        B i
    else if hiJ : i ∈ J then
      A ⟨i, hiJ⟩
    else
      B i
  refine ⟨L, C, ?_, ?_⟩
  · -- The full coordinate family stays inside `E`, using `IsPiSystem` on the overlap.
    rw [Set.mem_pi]
    intro i _
    dsimp [C]
    by_cases hiK : i ∈ K
    · by_cases hiJ : i ∈ J
      · have hx₁i : x i ∈ A ⟨i, hiJ⟩ := hx₁ ⟨i, hiJ⟩ (mem_univ _)
        have hx₂i : x i ∈ B i := hx₂ i hiK
        have hne : (A ⟨i, hiJ⟩ ∩ B i : Set (Ω i)).Nonempty := ⟨x i, hx₁i, hx₂i⟩
        simpa [hiK, hiJ] using hE_pi i (A ⟨i, hiJ⟩) (hA' ⟨i, hiJ⟩) (B i) (hB' i) hne
      · simpa [hiK, hiJ] using hB' i
    · by_cases hiJ : i ∈ J
      · simpa [hiK, hiJ] using hA' ⟨i, hiJ⟩
      · simpa [hiK, hiJ] using hB' i
  · -- Compare the intersection and the square cylinder coordinatewise on `L = J ∪ K`.
    ext y
    rw [Set.mem_inter_iff, MeasureTheory.mem_cylinder, Set.mem_pi, Set.mem_pi, Set.mem_pi]
    constructor
    · intro hy i hiL
      dsimp [C]
      by_cases hiK : i ∈ K
      · by_cases hiJ : i ∈ J
        · have hy₁ : y i ∈ A ⟨i, hiJ⟩ := hy.1 ⟨i, hiJ⟩ (mem_univ _)
          have hy₂ : y i ∈ B i := hy.2 i hiK
          simpa [hiK, hiJ] using And.intro hy₁ hy₂
        · simpa [hiK, hiJ] using hy.2 i hiK
      · have hiJ : i ∈ J := (Finset.mem_union.mp hiL).resolve_right hiK
        have hy₁ : y i ∈ A ⟨i, hiJ⟩ := hy.1 ⟨i, hiJ⟩ (mem_univ _)
        simpa [hiK, hiJ] using hy₁
    · intro hy
      refine ⟨?_, ?_⟩
      · intro j _
        have hyL := hy j.1 (Finset.mem_union.mpr <| Or.inl j.2)
        by_cases hjK : j.1 ∈ K
        · have hyLj : y j.1 ∈ A j ∩ B j.1 := by
            simpa [C, L, hjK, j.2] using hyL
          exact hyLj.1
        · simpa [C, L, hjK, j.2] using hyL
      · intro i hiL
        have hyL' : y i ∈ C i := hy i (Finset.mem_union.mpr <| Or.inr hiL)
        dsimp [C] at hyL'
        by_cases hiJ : i ∈ J
        · by_cases hiK : i ∈ K
          · have hyLi : y i ∈ A ⟨i, hiJ⟩ ∩ B i := by
              simpa [hiK, hiJ] using hyL'
            exact hyLi.2
          · exact (hiK hiL).elim
        · by_cases hiK : i ∈ K
          · simpa [hiK, hiJ] using hyL'
          · exact (hiK hiL).elim

/-- Intersecting a generator set from the restricted-cylinder union with
 a square cylinder again lands in `𝒵_*^{E,R}`. -/
private theorem
    inter_mem_finiteUnionSquareCylinders_of_mem_iUnion
    (hE_pi : ∀ i, IsPiSystem (E i))
    {s t : Set ((i : ι) → Ω i)}
    (hs : s ∈ ⋃ J : Finset ι, squareCylindersWithBase E J)
    (ht : t ∈ squareCylinders E) :
    s ∩ t ∈ finiteUnionSquareCylinders E := by
  rcases (s ∩ t).eq_empty_or_nonempty with hst | hst
  · rw [hst]
    exact empty_mem_finiteUnionSquareCylinders
  · -- The nonempty intersection is itself a square cylinder, hence a singleton finite union.
    rcases Set.mem_iUnion.mp hs with ⟨J, hsJ⟩
    exact mem_finiteUnionSquareCylinders_of_mem_squareCylinders
      (inter_mem_squareCylinders_of_mem_withBase hE_pi hsJ ht hst)

variable [mΩ : ∀ i, MeasurableSpace (Ω i)]

/-- Rectangular cylinders with finite bases generate the product σ-algebra when their coordinate
families generate the factor σ-algebras. -/
theorem generateFrom_iUnion_squareCylindersWithBase
    (hE : ∀ i, generateFrom (E i) = mΩ i)
    :
    generateFrom (⋃ J : Finset ι, squareCylindersWithBase E J) =
      (MeasurableSpace.pi : MeasurableSpace ((i : ι) → Ω i)) := by
  classical
  refine le_antisymm ?_ ?_
  · -- Each restricted rectangular cylinder is measurable in the ambient product `σ`-algebra.
    refine MeasurableSpace.generateFrom_le ?_
    intro s hs
    rw [mem_iUnion] at hs
    rcases hs with ⟨J, hsJ⟩
    rcases hsJ with ⟨A, hA, rfl⟩
    have hA' : ∀ j : J, A j ∈ E j.1 := by
      simpa [Set.mem_pi] using hA
    have hAmeas : ∀ j : J, MeasurableSet (A j) := by
      intro j
      have hAj_meas : @MeasurableSet (Ω j.1) (generateFrom (E j.1)) (A j) :=
        measurableSet_generateFrom (hA' j)
      rwa [hE j.1] at hAj_meas
    have hBox : MeasurableSet (Set.pi univ A) := MeasurableSet.pi countable_univ (fun j _ ↦ hAmeas j)
    simpa [MeasureTheory.cylinder] using hBox.preimage (Finset.measurable_restrict J)
  · rw [← generateFrom_iUnion_eval_preimage hE]
    apply generateFrom_le
    intro s hs
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp hs
    apply measurableSet_generateFrom
    refine Set.mem_iUnion.mpr ⟨({i} : Finset ι), ?_⟩
    let A : ∀ j : ({i} : Finset ι), Set (Ω j.1) := fun j ↦ by
      rcases j with ⟨j, hj⟩
      have hj' : j = i := by
        simpa using hj
      subst hj'
      exact u
    refine ⟨A, ?_, ?_⟩
    · rw [Set.mem_pi]
      intro j _
      rcases j with ⟨j, hj⟩
      have hj' : j = i := by
        simpa using hj
      subst hj'
      simpa using hu
    · ext x
      constructor
      · intro hx
        rw [MeasureTheory.mem_cylinder, Set.mem_pi] at hx
        simpa [A] using hx ⟨i, by simp⟩ (mem_univ _)
      · intro hx
        rw [MeasureTheory.mem_cylinder, Set.mem_pi]
        intro j _
        rcases j with ⟨j, hj⟩
        have hj' : j = i := by
          simpa using hj
        subst hj'
        simpa [A] using hx

/-- Rectangular cylinders with finite bases and measurable sections generate the product σ-algebra. -/
theorem generateFrom_iUnion_measurableSquareCylindersWithBase :
    generateFrom (⋃ J : Finset ι, measurableSquareCylindersWithBase J) =
      (MeasurableSpace.pi : MeasurableSpace (∀ i, Ω i)) :=
  generateFrom_iUnion_squareCylindersWithBase (fun _ ↦ generateFrom_measurableSet)

/-- A σ-finite measure is determined by its values on finite unions of square cylinders from
generating coordinate π-systems if an increasing sequence of square cylinders of finite measure
covers the product. -/
theorem Measure.ext_of_finiteUnionSquareCylinders
    {μ ν : Measure ((i : ι) → Ω i)}
    [SigmaFinite μ]
    (hE : ∀ i, generateFrom (E i) = mΩ i)
    (hE_pi : ∀ i, IsPiSystem (E i))
    (B : ℕ → Set ((i : ι) → Ω i))
    (hB_mem : ∀ n, B n ∈ squareCylinders E)
    (_hB_mono : Monotone B)
    (hB_spanning : (⋃ n, B n) = univ)
    (hB_finite : ∀ n, μ (B n) < ⊤)
    (h_eq : ∀ s ∈ finiteUnionSquareCylinders E, μ s = ν s) :
    μ = ν := by
  classical
  let C : Set (Set ((i : ι) → Ω i)) :=
    ⋃ J : Finset ι, squareCylindersWithBase E J
  let T : Set (Set ((i : ι) → Ω i)) := Set.range B
  -- Square cylinders supply the cover and the finite-base families supply the generating π-system.
  have h_gen :
      (MeasurableSpace.pi : MeasurableSpace ((i : ι) → Ω i)) = generateFrom C := by
    simpa [C] using (generateFrom_iUnion_squareCylindersWithBase hE).symm
  have hC : IsPiSystem C := by
    simpa [C] using isPiSystem_iUnion_squareCylindersWithBase_of_isPiSystem hE_pi
  have hT_countable : T.Countable := by
    simpa [T] using Set.countable_range B
  have hU : ⋃₀ T = univ := by
    simpa [T, Set.sUnion_range] using hB_spanning
  have htop : ∀ t ∈ T, μ t ≠ ⊤ := by
    rintro t ⟨n, rfl⟩
    exact ne_top_of_lt (hB_finite n)
  have hST_eq : ∀ t ∈ T, ∀ s ∈ C, μ (s ∩ t) = ν (s ∩ t) := by
    rintro t ⟨n, rfl⟩ s hs
    -- The intersection stays inside `𝒵_*^{E,R}`, so the hypothesis `h_eq` applies.
    exact h_eq (s ∩ B n)
      (inter_mem_finiteUnionSquareCylinders_of_mem_iUnion
        hE_pi hs (hB_mem n))
  have hT_eq : ∀ t ∈ T, μ t = ν t := by
    rintro t ⟨n, rfl⟩
    -- Each cover set is itself a singleton finite union of restricted cylinders.
    exact h_eq (B n)
      (mem_finiteUnionSquareCylinders_of_mem_squareCylinders (hB_mem n))
  exact Measure.ext_of_generateFrom_of_cover h_gen hT_countable hC hU htop hST_eq hT_eq

end MeasureTheory

namespace MeasureTheory

open Filter
open scoped Topology

variable {I : Type u} {Ω : I → Type v} [∀ i, MeasurableSpace (Ω i)]

/-- Pushing a subsystem measure forward by `extendCoordinates` evaluates
on `restrict`-preimages exactly as the original subsystem measure does. -/
lemma map_extendCoordinates_preimage_restrict
    (J : Set I) [DecidablePred J] [∀ i, Nonempty (Ω i)] (μ : Measure ((j : J) → Ω j))
    {A : Set ((j : J) → Ω j)} (hA : MeasurableSet A) :
    μ.map (extendCoordinates (Ω := Ω) J) (J.domRestrict ⁻¹' A) = μ A := by
  -- Proof comment: rewrite the mapped measure on the preimage and collapse the restriction of the
  -- extension with `restrict_extendCoordinates`.
  rw [Measure.map_apply (s := J.domRestrict ⁻¹' A)
      (measurable_extendCoordinates (Ω := Ω) J) (hA.preimage (Set.measurable_restrict J))]
  change
    μ ((fun x : ((j : J) → Ω j) ↦ J.domRestrict (extendCoordinates (Ω := Ω) J x)) ⁻¹' A) = μ A
  have hrestrict :
      (fun x : ((j : J) → Ω j) ↦ J.domRestrict (extendCoordinates (Ω := Ω) J x)) = fun x ↦ x := by
    funext x
    exact restrict_extendCoordinates (Ω := Ω) J x
  simp [hrestrict]

/-- If `A` is measurable in `cylinderEvents J` and `J ⊆ U`, then `A`
is also the pullback of a measurable set on the larger subsystem `U`. -/
lemma exists_restrict_preimage_of_subset_cylinderEvents
    {J U : Set I} (hJU : J ⊆ U) {A : Set ((i : I) → Ω i)}
    (hA : MeasurableSet[cylinderEvents J] A) :
    ∃ B : Set ((u : U) → Ω u), MeasurableSet B ∧ A = U.domRestrict ⁻¹' B := by
  -- Proof comment: first realize `A` as a `J.restrict`-preimage, then precompose the subsystem
  -- representative with the canonical restriction `U → J`.
  have hAJ :
      A ∈ {s : Set ((i : I) → Ω i) | ∃ B : Set ((j : J) → Ω j), MeasurableSet B ∧
        s = J.domRestrict ⁻¹' B} := by
    rw [← measurableSets_cylinderEvents_eq_restrict_preimages J]
    exact hA
  rcases hAJ with ⟨C, hC, hEq⟩
  refine ⟨domRestrict₂ (π := Ω) hJU ⁻¹' C,
    hC.preimage (Set.measurable_restrict₂ (X := Ω) hJU), ?_⟩
  change A = J.domRestrict ⁻¹' C
  exact hEq

/-- A sequence of events, each measurable on a countable coordinate support, is measurable
on a single countable support. -/
lemma exists_countable_cylinderSupport_forall
    (A : ℕ → Set ((i : I) → Ω i))
    (hA : ∀ n, ∃ J : Set I, J.Countable ∧ MeasurableSet[cylinderEvents J] (A n)) :
    ∃ J : Set I, J.Countable ∧ ∀ n, MeasurableSet[cylinderEvents J] (A n) := by
  classical
  choose J hJcount hJmeas using hA
  refine ⟨⋃ n, J n, Set.countable_iUnion hJcount, ?_⟩
  intro n
  -- Proof comment: enlarge the `n`th countable support into the single union support.
  exact
    (cylinderEvents_mono (show J n ⊆ ⋃ k, J k from by
      intro i hi
      exact Set.mem_iUnion.2 ⟨n, hi⟩)) _ (hJmeas n)

/-- Every measurable set is pulled back from a measurable set on some
countable subsystem. -/
lemma exists_countable_restrict_preimage_of_measurableSet
    {A : Set ((i : I) → Ω i)} (hA : MeasurableSet A) :
    ∃ J : Set I, J.Countable ∧
      ∃ B : Set ((j : J) → Ω j), MeasurableSet B ∧ A = J.domRestrict ⁻¹' B := by
  -- Proof comment: choose a countable cylinder support and then rewrite cylinder measurability by
  -- the `restrict`-preimage characterization of cylinder measurability.
  rcases (MeasureTheory.measurableSet_pi_iff_exists_countable_cylinderEvents.mp hA) with ⟨J, hJ, hAJ⟩
  have hAJ' : ∃ B : Set ((j : J) → Ω j), MeasurableSet B ∧ A = J.domRestrict ⁻¹' B := by
    have hmem :
        A ∈ {s : Set ((i : I) → Ω i) | MeasurableSet[cylinderEvents J] s} := hAJ
    change A ∈ {s : Set ((i : I) → Ω i) | ∃ B : Set ((j : J) → Ω j), MeasurableSet B ∧
      s = J.domRestrict ⁻¹' B}
    rw [← measurableSets_cylinderEvents_eq_restrict_preimages J]
    exact hmem
  rcases hAJ' with ⟨B, hB, hEq⟩
  exact ⟨J, hJ, B, hB, hEq⟩

/-- Countably many measurable sets can be realized on one countable
subsystem by pulling measurable sets back along `restrict`. -/
lemma exists_countable_restrict_preimage_forall
    (A : ℕ → Set ((i : I) → Ω i)) (hA : ∀ n, MeasurableSet (A n)) :
    ∃ J : Set I, J.Countable ∧
      ∀ n, ∃ B : Set ((j : J) → Ω j), MeasurableSet B ∧ A n = J.domRestrict ⁻¹' B := by
  have hCylinder : ∀ n, ∃ J : Set I, J.Countable ∧ MeasurableSet[cylinderEvents J] (A n) := by
    intro n
    exact (MeasureTheory.measurableSet_pi_iff_exists_countable_cylinderEvents.mp (hA n))
  rcases exists_countable_cylinderSupport_forall (A := A) hCylinder with ⟨J, hJ, hJmeas⟩
  refine ⟨J, hJ, ?_⟩
  intro n
  -- Proof comment: once the support is fixed, each set becomes a measurable subsystem preimage.
  have hAJ : MeasurableSet[cylinderEvents J] (A n) := hJmeas n
  have hAJ' : ∃ B : Set ((j : J) → Ω j), MeasurableSet B ∧ A n = J.domRestrict ⁻¹' B := by
    have hmem :
        A n ∈ {s : Set ((i : I) → Ω i) | MeasurableSet[cylinderEvents J] s} := hAJ
    change A n ∈ {s : Set ((i : I) → Ω i) | ∃ B : Set ((j : J) → Ω j), MeasurableSet B ∧
      s = J.domRestrict ⁻¹' B}
    rw [← measurableSets_cylinderEvents_eq_restrict_preimages J]
    exact hmem
  rcases hAJ' with ⟨B, hB, hEq⟩
  exact ⟨B, hB, hEq⟩

/-- The union of countably many measurable sets is still pulled back
from one measurable set on a countable subsystem. -/
private lemma exists_countable_restrict_preimage_iUnion
    (A : ℕ → Set ((i : I) → Ω i)) (hA : ∀ n, MeasurableSet (A n)) :
    ∃ J : Set I, J.Countable ∧
      ∃ B : Set ((j : J) → Ω j), MeasurableSet B ∧ (⋃ n, A n) = J.domRestrict ⁻¹' B := by
  rcases exists_countable_restrict_preimage_forall (A := A) hA with ⟨J, hJ, hJrepr⟩
  choose B hBmeas hBeq using hJrepr
  refine ⟨J, hJ, ⋃ n, B n, MeasurableSet.iUnion hBmeas, ?_⟩
  -- Proof comment: `restrict` commutes with countable unions, so the subsystem representatives
  -- glue by taking the union on the subsystem space.
  ext x
  simp [hBeq]

/-- A decreasing sequence of sets agrees with the finite intersection of
its first `n + 1` terms. -/
private lemma biInter_range_eq_of_antitone
    {α : Type*} (A : ℕ → Set α) (hA : Antitone A) (n : ℕ) :
    (⋂ m ∈ Finset.range (n + 1), A m) = A n := by
  ext x
  constructor
  · intro hx
    -- Proof comment: membership in the finite intersection includes the terminal index `n`.
    have hx' : ∀ m, m ∈ Finset.range (n + 1) → x ∈ A m := by
      simpa [Set.mem_iInter] using hx
    exact hx' n (by simp)
  · intro hx
    -- Proof comment: antitonicity pushes membership in `A n` down to every earlier set.
    simpa [Set.mem_iInter] using
      (fun m hm ↦ hA (Nat.le_of_lt_succ <| Finset.mem_range.mp hm) hx)

/-- A measurable decreasing sequence can be realized on one countable
subsystem by a measurable decreasing sequence of subsystem sets. -/
lemma exists_countable_restrict_preimage_of_antitone
    (A : ℕ → Set ((i : I) → Ω i)) (hA : ∀ n, MeasurableSet (A n)) (hMono : Antitone A) :
    ∃ J : Set I, J.Countable ∧
      ∃ B : ℕ → Set ((j : J) → Ω j),
        (∀ n, MeasurableSet (B n)) ∧
          (∀ n, A n = J.domRestrict ⁻¹' B n) ∧
          Antitone B := by
  rcases exists_countable_restrict_preimage_forall (A := A) hA with ⟨J, hJ, hJrepr⟩
  choose B hB hEq using hJrepr
  let C : ℕ → Set ((j : J) → Ω j) := fun n ↦ ⋂ m ∈ Finset.range (n + 1), B m
  refine ⟨J, hJ, C, ?_, ?_, ?_⟩
  · intro n
    -- Proof comment: each `C n` is a finite intersection of measurable subsystem sets.
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ hB m
  · intro n
    -- Proof comment: pull the finite intersection back along `restrict`, then collapse it with
    -- the antitone identity from `biInter_range_eq_of_antitone`.
    calc
      A n = ⋂ m ∈ Finset.range (n + 1), A m := by
        symm
        exact biInter_range_eq_of_antitone A hMono n
      _ = J.domRestrict ⁻¹' C n := by
        ext x
        simp [C, hEq]
  · intro n m hnm
    -- Proof comment: the later finite intersection contains every factor from the earlier one.
    intro x
    simp only [C, Set.mem_iInter]
    intro hx k hk
    exact hx k (Finset.mem_range.mpr <| lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hnm))

omit [∀ i, MeasurableSpace (Ω i)] in
/-- With nonempty coordinate spaces, a sequence of events on a restricted product has empty
intersection if its restriction preimages have empty intersection. -/
private lemma iInter_eq_empty_of_restrict_preimage
    (J : Set I) [DecidablePred J] [∀ i, Nonempty (Ω i)]
    (A : ℕ → Set ((i : I) → Ω i)) (B : ℕ → Set ((j : J) → Ω j))
    (hEq : ∀ n, A n = J.domRestrict ⁻¹' B n) (hEmpty : (⋂ n, A n) = ∅) :
    (⋂ n, B n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  have hxA : ∀ n, extendCoordinates (Ω := Ω) J x ∈ A n := by
    intro n
    rw [hEq n]
    -- Proof comment: extend a subsystem point to the ambient product and use that restriction
    -- of the extension is the original subsystem point.
    have hrestrict : J.domRestrict (extendCoordinates (Ω := Ω) J x) = x :=
      restrict_extendCoordinates (Ω := Ω) J x
    change J.domRestrict (extendCoordinates (Ω := Ω) J x) ∈ B n
    rw [hrestrict]
    exact Set.mem_iInter.mp hx n
  have hLift : extendCoordinates (Ω := Ω) J x ∈ ⋂ n, A n :=
    Set.mem_iInter.2 hxA
  have : extendCoordinates (Ω := Ω) J x ∈ (∅ : Set ((i : I) → Ω i)) := by
    -- Proof comment: the lifted point would lie in the ambient empty intersection, contradiction.
    simpa [hEmpty] using hLift
  simpa using this

/-- With nonempty coordinate spaces, a decreasing sequence of measurable events with empty
intersection is the pullback of such a sequence on a countable set of coordinates. -/
lemma exists_countable_restrict_preimage_of_antitone_empty
    [∀ i, Nonempty (Ω i)]
    (A : ℕ → Set ((i : I) → Ω i)) (hA : ∀ n, MeasurableSet (A n)) (hMono : Antitone A)
    (hEmpty : (⋂ n, A n) = ∅) :
    ∃ J : Set I, J.Countable ∧
      ∃ B : ℕ → Set ((j : J) → Ω j),
        (∀ n, MeasurableSet (B n)) ∧
          (∀ n, A n = J.domRestrict ⁻¹' B n) ∧
          Antitone B ∧
          (⋂ n, B n) = ∅ := by
  classical
  rcases exists_countable_restrict_preimage_of_antitone
      (Ω := Ω) A hA hMono with ⟨J, hJ, B, hB, hEq, hBmono⟩
  refine ⟨J, hJ, B, hB, hEq, hBmono, ?_⟩
  -- Proof comment: apply the subsystem-lifting contradiction once the ambient intersection is
  -- known to be empty.
  letI : DecidablePred J := fun i => Classical.propDecidable (J i)
  exact iInter_eq_empty_of_restrict_preimage (Ω := Ω) J A B hEq hEmpty

/-- If a decreasing sequence of measurable events on a restricted product has restriction
preimages with empty intersection, the pushforward of a finite measure by coordinate extension
assigns masses tending to zero to those preimages. -/
lemma tendsto_zero_map_extendCoordinates_of_antitone
    (J : Set I) [DecidablePred J] [∀ i, Nonempty (Ω i)]
    (μ : Measure ((j : J) → Ω j)) [IsFiniteMeasure μ]
    (A : ℕ → Set ((i : I) → Ω i)) (B : ℕ → Set ((j : J) → Ω j))
    (hB : ∀ n, MeasurableSet (B n)) (hEq : ∀ n, A n = J.domRestrict ⁻¹' B n)
    (hMono : Antitone B) (hEmpty : (⋂ n, A n) = ∅) :
    Tendsto (fun n ↦ μ.map (extendCoordinates (Ω := Ω) J) (A n)) atTop (nhds 0) := by
  have hEmptyB : (⋂ n, B n) = ∅ :=
    iInter_eq_empty_of_restrict_preimage (Ω := Ω) J A B hEq hEmpty
  have hTendsto :
      Tendsto (fun n ↦ μ (B n)) atTop (nhds (μ (⋂ n, B n))) := by
    refine MeasureTheory.tendsto_measure_iInter_atTop ?_ hMono ?_
    · intro n
      exact (hB n).nullMeasurableSet
    · exact ⟨0, (measure_lt_top μ (B 0)).ne⟩
  have hTendstoZero :
      Tendsto (fun n ↦ μ (B n)) atTop (nhds 0) := by
    -- Proof comment: continuity from above collapses to zero because the subsystem intersection
    -- is already empty.
    simpa [hEmptyB] using hTendsto
  -- Proof comment: rewrite the lifted ambient sets back to the subsystem representatives and use
  -- the previous continuity statement there.
  convert hTendstoZero using 1
  ext n
  rw [hEq n, map_extendCoordinates_preimage_restrict (Ω := Ω) J μ (hB n)]

omit [∀ i, MeasurableSpace (Ω i)] in
/-- Pulling back a subtype cylinder along `restrict J` gives the
corresponding ambient cylinder on the same finite coordinates. -/
lemma preimage_restrict_cylinder_eq
    {J : Set I} (L : Finset J) {S : Set ((l : L) → Ω l.1)} :
    J.domRestrict ⁻¹' cylinder L S =
      cylinder (L.map ⟨Subtype.val, Subtype.val_injective⟩)
        (pullbackToSubtypeSupport (Ω := Ω) L ⁻¹' S) := by
  -- Proof comment: both sides say that the ambient point restricted to the finite base `L`
  -- belongs to `S`.
  ext x
  change L.restrict (J.domRestrict x) ∈ S ↔
    pullbackToSubtypeSupport (Ω := Ω) L
      ((L.map ⟨Subtype.val, Subtype.val_injective⟩).restrict x) ∈ S
  rfl

/-- A cylinder with a measurable base is measurable in the cylinder σ-algebra of its own
finite support. -/
lemma measurableSet_cylinderEvents_cylinder
    (s : Finset I) {S : Set ((i : s) → Ω i)} (hS : MeasurableSet S) :
    MeasurableSet[cylinderEvents (X := Ω) (s : Set I)] (cylinder s S) := by
  -- Proof comment: a finite cylinder is the preimage of its base set under the restriction map to
  -- the same finite support.
  exact hS.preimage
    (MeasureTheory.measurable_restrict_cylinderEvents (X := Ω) (s : Set I))

end MeasureTheory

open scoped MeasureTheory

/-- A subset of a dependent product is measurable if and only if it is measurable in the
cylinder σ-algebra of some countable set of coordinates. -/
theorem measurableSet_iff_exists_countable_cylinderEvents
    {ι : Type u} {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] {s : Set ((i : ι) → Ω i)} :
    MeasurableSet s ↔ ∃ J : Set ι, J.Countable ∧ MeasurableSet[MeasureTheory.cylinderEvents J] s :=
  MeasureTheory.measurableSet_pi_iff_exists_countable_cylinderEvents
