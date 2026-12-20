/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import ReasLib.MeasureTheory.MeasurableSpace.Cylinders
public import ReasLib.Probability.Kernel.Trajectory
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Kolmogorov extension for standard Borel spaces

A compatible family of finite-dimensional probability laws on standard Borel
coordinate spaces extends uniquely to the full dependent product, with no
countability restriction on the index type.

On countable supports, disintegrating successive prefix laws gives transition
kernels whose trajectory law realizes the prescribed marginals. For an arbitrary
index type, countable supports suffice to check the premeasure on cylinder sets
before extending it to the product σ-algebra.
-/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

universe u v

namespace MeasureTheory

variable {I : Type u} {Ω : I → Type v}
variable [∀ i, MeasurableSpace (Ω i)]

/-- A measure on a dependent product is a projective limit of its finite restriction marginals. -/
lemma Measure.isProjectiveLimit_restrict (ν : Measure ((i : I) → Ω i)) :
    IsProjectiveLimit ν (fun J : Finset I ↦ ν.map J.restrict) := by
  intro J
  rfl

/-- Every coordinate space is nonempty because its singleton marginal is
a probability measure. -/
private lemma coordinateNonempty
    (P : ∀ J : Finset I, Measure ((j : J) → Ω j))
    [∀ J : Finset I, IsProbabilityMeasure (P J)]
    (i : I) : Nonempty (Ω i) := by
  classical
  exact (nonempty_of_isProbabilityMeasure (P ({i} : Finset I))).map (fun x ↦ x ⟨i, by simp⟩)

/-- A probability measure on the full product realizes the prescribed marginals on a support
if restriction to every finite subset of that support gives the specified measure. -/
@[expose] def IsAmbientMarginal
    (P : ∀ J : Finset I, Measure ((j : J) → Ω j))
    (J : Set I) (ν : Measure ((i : I) → Ω i)) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ K : Finset I, (↑K : Set I) ⊆ J → ν.map K.restrict = P K

/-- An ambient marginal realization evaluates a cylinder on its support by applying the
prescribed finite-dimensional law to the base event. -/
lemma IsAmbientMarginal.measure_cylinder
    {P : ∀ J : Finset I, Measure ((j : J) → Ω j)}
    {J : Set I} {ν : Measure ((i : I) → Ω i)}
    (hν : IsAmbientMarginal (Ω := Ω) P J ν)
    {K : Finset I} (hK : (↑K : Set I) ⊆ J)
    {S : Set ((j : K) → Ω j)} (hS : MeasurableSet S) :
    ν (cylinder K S) = P K S := by
  -- Proof comment: rewrite the cylinder through the finite restriction map and then apply the
  -- owner identity on the support `K`.
  rw [cylinder, ← Measure.map_apply (Finset.measurable_restrict _) hS, hν.2 K hK]

/-- An ambient marginal realization on a set of coordinates realizes the same marginals on
every smaller set of coordinates. -/
lemma IsAmbientMarginal.mono
    {P : ∀ J : Finset I, Measure ((j : J) → Ω j)}
    {J U : Set I} {ν : Measure ((i : I) → Ω i)}
    (hν : IsAmbientMarginal (Ω := Ω) P U ν) (hJU : J ⊆ U) :
    IsAmbientMarginal (Ω := Ω) P J ν := by
  refine ⟨hν.1, ?_⟩
  intro K hK
  exact hν.2 K (Set.Subset.trans hK hJU)

/-- Two ambient realizations of the same marginals on a support agree on all measurable
cylinders supported there. -/
lemma IsAmbientMarginal.eq_on_cylinder
    {P : ∀ J : Finset I, Measure ((j : J) → Ω j)}
    {J : Set I} {ν₁ ν₂ : Measure ((i : I) → Ω i)}
    (hν₁ : IsAmbientMarginal (Ω := Ω) P J ν₁)
    (hν₂ : IsAmbientMarginal (Ω := Ω) P J ν₂)
    {K : Finset I} (hK : (↑K : Set I) ⊆ J)
    {S : Set ((j : K) → Ω j)} (hS : MeasurableSet S) :
    ν₁ (cylinder K S) = ν₂ (cylinder K S) := by
  -- Proof comment: both owners reduce the same cylinder to the same finite-dimensional marginal
  -- `P K`.
  rw [hν₁.measure_cylinder hK hS, hν₂.measure_cylinder hK hS]

/-- Two ambient realizations of the same marginals on nested supports have equal pushforwards
to the smaller restricted product. -/
lemma IsAmbientMarginal.map_restrict_eq_of_subset
    {P : ∀ J : Finset I, Measure ((j : J) → Ω j)}
    {J U : Set I} {νJ νU : Measure ((i : I) → Ω i)}
    (hJU : J ⊆ U)
    (hνJ : IsAmbientMarginal (Ω := Ω) P J νJ)
    (hνU : IsAmbientMarginal (Ω := Ω) P U νU) :
    νJ.map J.domRestrict = νU.map J.domRestrict := by
  let μJ : Measure ((j : J) → Ω j) := νJ.map J.domRestrict
  let μU : Measure ((j : J) → Ω j) := νU.map J.domRestrict
  have hRestrict : Measurable (J.domRestrict : ((i : I) → Ω i) → ((j : J) → Ω j)) :=
    Set.measurable_restrict J
  have hμJ : μJ Set.univ = 1 := by
    change νJ.map J.domRestrict Set.univ = 1
    rw [Measure.map_apply hRestrict MeasurableSet.univ, Set.preimage_univ]
    exact hνJ.1.measure_univ
  have hμU : μU Set.univ = 1 := by
    change νU.map J.domRestrict Set.univ = 1
    rw [Measure.map_apply hRestrict MeasurableSet.univ, Set.preimage_univ]
    exact hνU.1.measure_univ
  -- Local instance justification (proof-local temporary data): finite-measure extensionality needs finiteness of the projected measure μJ, whose total mass is one by the marginal hypothesis.
  haveI : IsFiniteMeasure μJ := ⟨by rw [hμJ]; exact ENNReal.one_lt_top⟩
  refine ext_of_generate_finite
    (measurableCylinders (fun j : J ↦ Ω j))
    generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders
    ?_
    ?_
  · intro s hs
    rcases (mem_measurableCylinders s).mp hs with ⟨L, S, hS, rfl⟩
    let K : Finset I := L.map ⟨Subtype.val, Subtype.val_injective⟩
    let T : Set ((k : K) → Ω k) := pullbackToSubtypeSupport (Ω := Ω) L ⁻¹' S
    have hT : MeasurableSet T := hS.preimage (measurable_pullbackToSubtypeSupport (Ω := Ω) L)
    have hKJ : (↑K : Set I) ⊆ J := by
      intro i hi
      rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
      exact j.2
    calc
      μJ (cylinder L S) = νJ (cylinder K T) := by
        change νJ.map J.domRestrict (cylinder L S) = νJ (cylinder K T)
        rw [Measure.map_apply hRestrict hS.cylinder, preimage_restrict_cylinder_eq]
      _ = P K T := hνJ.measure_cylinder hKJ hT
      _ = νU (cylinder K T) := by
        symm
        exact hνU.measure_cylinder (Set.Subset.trans hKJ hJU) hT
      _ = μU (cylinder L S) := by
        change νU (cylinder K T) = νU.map J.domRestrict (cylinder L S)
        rw [Measure.map_apply hRestrict hS.cylinder, preimage_restrict_cylinder_eq]
  · exact hμJ.trans hμU.symm

/-- Two ambient realizations of the same marginals on nested supports agree on every event
measurable in the cylinder σ-algebra of the smaller support. -/
lemma IsAmbientMarginal.eq_on_cylinderEvents_of_subset
    {P : ∀ J : Finset I, Measure ((j : J) → Ω j)}
    {J U : Set I} {νJ νU : Measure ((i : I) → Ω i)}
    (hJU : J ⊆ U)
    (hνJ : IsAmbientMarginal (Ω := Ω) P J νJ)
    (hνU : IsAmbientMarginal (Ω := Ω) P U νU)
    {A : Set ((i : I) → Ω i)} (hA : MeasurableSet[cylinderEvents J] A) :
    νJ A = νU A := by
  rcases (show A ∈
      {s : Set ((i : I) → Ω i) | ∃ B : Set ((j : J) → Ω j), MeasurableSet B ∧
        s = J.domRestrict ⁻¹' B} from by
      rw [← measurableSets_cylinderEvents_eq_restrict_preimages J]
      exact hA) with ⟨B, hB, hEq⟩
  -- Proof comment: evaluate both ambient measures through the same restricted product event, then
  -- use equality of the restricted pushforwards.
  have hRestrict : Measurable (J.domRestrict : ((i : I) → Ω i) → ((j : J) → Ω j)) :=
    Set.measurable_restrict J
  rw [hEq, ← Measure.map_apply (μ := νJ) hRestrict hB,
    ← Measure.map_apply (μ := νU) hRestrict hB,
    hνJ.map_restrict_eq_of_subset hJU hνU]

/-- A projective family of probability measures admits an ambient realization on any finite
set of coordinates, by extending the prescribed marginal on that set. -/
lemma exists_ambientMarginal_of_finite
    (P : ∀ J : Finset I, Measure ((j : J) → Ω j))
    [∀ J : Finset I, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) {J : Set I} (hJ : J.Finite) :
    ∃ ν : Measure ((i : I) → Ω i), IsAmbientMarginal (Ω := Ω) P J ν := by
  classical
  let K : Finset I := hJ.toFinset
  have hK : (K : Set I) = J := by
    ext i
    simp [K]
  -- Local instance justification (proof-local temporary data): Singleton marginal laws give the nonempty coordinates required by the finite extension map.
  letI : ∀ i, Nonempty (Ω i) := fun i ↦ coordinateNonempty (Ω := Ω) P i
  refine ⟨(P K).map (extendCoordinatesFinset (Ω := Ω) K), ?_⟩
  refine ⟨Measure.isProbabilityMeasure_map
    ((measurable_extendCoordinatesFinset (Ω := Ω) K).aemeasurable), ?_⟩
  intro L hLJ
  have hLK : L ⊆ K := by
    intro i hi
    have : i ∈ J := hLJ hi
    simpa [hK.symm] using this
  -- Proof comment: after extending the full finite tuple on `K`, restricting to `L` is exactly
  -- the finite projection `restrict₂ hLK`, so projectivity of `P` closes the marginal identity.
  calc
    ((P K).map (extendCoordinatesFinset (Ω := Ω) K)).map L.restrict
        = (P K).map (L.restrict ∘ extendCoordinatesFinset (Ω := Ω) K) := by
            rw [Measure.map_map (Finset.measurable_restrict L)
              (measurable_extendCoordinatesFinset (Ω := Ω) K)]
    _ = (P K).map (Finset.restrict₂ hLK) := by
          rw [restrict_comp_extendCoordinatesFinset (Ω := Ω) hLK]
    _ = P L := (hP K L hLK).symm

/-- The first `n + 1` points of an enumeration of a countable support,
recorded as a finite subsystem of the subtype `J`. -/
private noncomputable def prefixSupport
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) : Finset J :=
  Finset.univ.map
    ⟨fun i : Finset.Iic n ↦ e i, by
      intro a b hab
      exact Subtype.ext (e.injective hab)⟩

/-- The ambient finite support obtained by forgetting the subtype
wrappers on `prefixSupport e n`. -/
private noncomputable def prefixAmbientSupport
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) : Finset I :=
  (prefixSupport e n).map ⟨Subtype.val, Subtype.val_injective⟩

/-- The finite prefix `Iic n` of `ℕ` is equivalent to the finite
subsystem consisting of the first `n + 1` enumerated points of `J`. -/
private noncomputable def prefixSupportEquiv
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) : Finset.Iic n ≃ prefixSupport e n where
  toFun i := ⟨e i, by
    exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  invFun j := ⟨e.symm j.1, by
    rcases Finset.mem_map.1 j.2 with ⟨i, -, hji⟩
    have hEq : e i = j.1 := hji
    have hi : e.symm j.1 = i := by
      apply e.injective
      simpa [hEq]
    simpa [hi] using i.2⟩
  left_inv i := by
    -- Proof comment: the enumeration and its inverse cancel on the index `i`.
    apply Subtype.ext
    simpa using e.left_inv i
  right_inv j := by
    -- Proof comment: every point of the finite prefix support comes from a unique index in
    -- `Iic n`, so applying the inverse recovers that support point.
    apply Subtype.ext
    simpa using e.right_inv j.1

/-- Reindexing tuples from the finite subsystem `prefixSupport e n` to
the ordered prefix `Iic n` is a measurable equivalence. -/
private noncomputable def prefixSupportMeasurableEquiv
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) :
    ((j : prefixSupport e n) → Ω j.1) ≃ᵐ ((i : Finset.Iic n) → Ω ((e i).1)) :=
  -- Proof comment: keep the codomain in the `prefixSupportEquiv` spelling world so dependent
  -- tuple reindexing does not rely on elaborator normalization across equivalent index terms.
  show ((j : prefixSupport e n) → Ω j.1) ≃ᵐ
      ((i : Finset.Iic n) → Ω ((prefixSupportEquiv e n i).1)) from
    (MeasurableEquiv.piCongrLeft
      (fun j : prefixSupport e n ↦ Ω j.1) (prefixSupportEquiv e n)).symm

/-- After transporting the whole subtype product to an `ℕ`-indexed
product, restricting back to a finite prefix support is exactly the same as first taking the
ordered prefix and then transporting it back to that finite subtype support. -/
private lemma prefixSupportRestrict_comp_reindex_symm
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) :
    (prefixSupport e n).restrict ∘ (MeasurableEquiv.piCongrLeft (fun j : J ↦ Ω j.1) e) =
      (prefixSupportMeasurableEquiv (Ω := Ω) e n).symm ∘
        Preorder.frestrictLe (π := fun i : ℕ ↦ Ω ((e i).1)) n := by
  funext x
  funext j
  -- Proof comment: every point of `prefixSupport e n` is represented by some `i : Iic n`, and
  -- both composites simply read the `i`-th coordinate of the `ℕ`-indexed tuple `x`.
  rcases Finset.mem_map.1 j.2 with ⟨i, -, hij⟩
  have hj :
      (⟨e i, Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩⟩ : prefixSupport e n) = j := by
    apply Subtype.ext
    exact hij
  cases hj
  have hwhole :
      ((MeasurableEquiv.piCongrLeft (fun j : J ↦ Ω j.1) e) x) (e i) = x i := by
    exact
      (MeasurableEquiv.piCongrLeft_apply_apply
        (e := e) (β := fun j : J ↦ Ω j.1) (x := x) (i := i))
  have hprefix :
      ((prefixSupportMeasurableEquiv (Ω := Ω) e n).symm
          (Preorder.frestrictLe (π := fun i : ℕ ↦ Ω ((e i).1)) n x))
        ⟨e i, Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩⟩ =
          (Preorder.frestrictLe (π := fun i : ℕ ↦ Ω ((e i).1)) n x) i := by
    exact MeasurableEquiv.piCongrLeft_apply_apply
      (e := prefixSupportEquiv e n)
      (β := fun j : prefixSupport e n ↦ Ω j.1)
      (x := Preorder.frestrictLe (π := fun i : ℕ ↦ Ω ((e i).1)) n x)
      (i := i)
  change ((MeasurableEquiv.piCongrLeft (fun j : J ↦ Ω j.1) e) x) (e i) =
    ((prefixSupportMeasurableEquiv (Ω := Ω) e n).symm
      (Preorder.frestrictLe (π := fun i : ℕ ↦ Ω ((e i).1)) n x))
      ⟨e i, Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  rw [hwhole, hprefix]
  rfl

/-- The enumerated finite prefix subsystem grows with the prefix length.
-/
private lemma prefixSupport_mono
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) :
    prefixSupport e n ⊆ prefixSupport e (n + 1) := by
  intro j hj
  -- Proof comment: the same enumerated point appears in the longer prefix because `Iic n`
  -- embeds into `Iic (n + 1)`.
  rcases Finset.mem_map.1 hj with ⟨i, -, rfl⟩
  exact Finset.mem_map.2
    ⟨⟨i.1, Finset.mem_Iic.mpr <|
        Nat.le_trans (Finset.mem_Iic.mp i.2) (Nat.le_succ n)⟩, Finset.mem_univ _, rfl⟩

/-- Every coordinate in `prefixAmbientSupport e n` lies in the ambient
countable support `J`. -/
private lemma prefixAmbientSupport_subset
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) :
    (↑(prefixAmbientSupport e n) : Set I) ⊆ J := by
  intro i hi
  rcases Finset.mem_map.1 hi with ⟨j, -, rfl⟩
  exact j.2

/-- Forgetting subtype wrappers preserves monotonicity of the
enumerated prefix supports. -/
private lemma prefixAmbientSupport_mono
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) :
    prefixAmbientSupport e n ⊆ prefixAmbientSupport e (n + 1) :=
  Finset.map_subset_map.mpr (prefixSupport_mono e n)

/-- Transport an ambient finite-prefix tuple to the ordered `Iic n`
coordinates determined by the enumeration `e`. -/
private noncomputable def prefixOrderedMap
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) :
    ((k : prefixAmbientSupport e n) → Ω k) → ((i : Finset.Iic n) → Ω ((e i).1)) :=
  prefixSupportMeasurableEquiv (Ω := Ω) e n ∘
    pullbackToSubtypeSupport (Ω := Ω) (prefixSupport e n)

/-- The ambient-prefix transport to ordered coordinates is measurable.
-/
private lemma measurable_prefixOrderedMap
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) :
    Measurable (prefixOrderedMap (Ω := Ω) e n) := by
  -- Proof comment: both stages are coordinatewise measurable, so their composition is measurable.
  exact (prefixSupportMeasurableEquiv (Ω := Ω) e n).measurable.comp
    (measurable_pullbackToSubtypeSupport (Ω := Ω) (prefixSupport e n))

/-- Reindexing the prescribed finite marginals by finite subsets of a subtype gives a
projective family on the subtype product. -/
lemma subtypeProjectiveFamily_of_ambientProjective
    (P : ∀ K : Finset I, Measure ((k : K) → Ω k))
    (hP : IsProjectiveMeasureFamily P) {J : Set I} :
    IsProjectiveMeasureFamily (α := fun j : J ↦ Ω j.1)
      (fun L : Finset J ↦
        show Measure ((l : L) → Ω l.1) from
          (P (L.map ⟨Subtype.val, Subtype.val_injective⟩)).map
            (pullbackToSubtypeSupport (Ω := Ω) L)) := by
  let Psub : ∀ L : Finset J, Measure ((l : L) → Ω l.1) :=
    fun L ↦
      show Measure ((l : L) → Ω l.1) from
        (P (L.map ⟨Subtype.val, Subtype.val_injective⟩)).map
          (pullbackToSubtypeSupport (Ω := Ω) L)
  intro U L hLU
  have hMapped : L.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      U.map ⟨Subtype.val, Subtype.val_injective⟩ :=
    Finset.map_subset_map.mpr hLU
  symm
  -- Proof comment: first push the large ambient marginal down to the smaller ambient support,
  -- then commute that restriction past the wrapper-forgetting map.
  calc
    (Psub U).map (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) hLU)
        = (P (U.map ⟨Subtype.val, Subtype.val_injective⟩)).map
            (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) hLU ∘
              pullbackToSubtypeSupport (Ω := Ω) U) := by
              simpa [Psub] using
                (Measure.map_map
                  (Finset.measurable_restrict₂ (X := fun j : J ↦ Ω j.1) hLU)
                  (measurable_pullbackToSubtypeSupport (Ω := Ω) U) :
                    ((P (U.map ⟨Subtype.val, Subtype.val_injective⟩)).map
                      (pullbackToSubtypeSupport (Ω := Ω) U)).map
                        (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) hLU) =
                    _)
    _ = (P (U.map ⟨Subtype.val, Subtype.val_injective⟩)).map
          (pullbackToSubtypeSupport (Ω := Ω) L ∘
            Finset.restrict₂ (π := fun i : I ↦ Ω i) hMapped) := by
              refine Measure.map_congr <| Filter.Eventually.of_forall fun x ↦ ?_
              exact (congrFun
                (pullbackToSubtypeSupport_comp_restrict₂ (Ω := Ω) hLU) x).symm
    _ = ((P (U.map ⟨Subtype.val, Subtype.val_injective⟩)).map
          (Finset.restrict₂ (π := fun i : I ↦ Ω i) hMapped)).map
            (pullbackToSubtypeSupport (Ω := Ω) L) := by
            simpa using
              (Measure.map_map
                (measurable_pullbackToSubtypeSupport (Ω := Ω) L)
                (Finset.measurable_restrict₂ hMapped) :
                  ((P (U.map ⟨Subtype.val, Subtype.val_injective⟩)).map
                    (Finset.restrict₂ (π := fun i : I ↦ Ω i) hMapped)).map
                      (pullbackToSubtypeSupport (Ω := Ω) L) =
                  _).symm
    _ = Psub L := by
          simpa [Psub] using congrArg
            (fun ν : Measure ((i : L.map ⟨Subtype.val, Subtype.val_injective⟩) → Ω i) ↦
              ν.map (pullbackToSubtypeSupport (Ω := Ω) L))
            (hP (U.map ⟨Subtype.val, Subtype.val_injective⟩)
              (L.map ⟨Subtype.val, Subtype.val_injective⟩) hMapped).symm

/-- The ordered-prefix reindexing commutes with successor-prefix
restriction on the subtype supports. -/
private lemma frestrictLe₂_prefixSupportMeasurableEquiv_succ
    {J : Set I} (e : ℕ ≃ J) (n : ℕ) :
    Preorder.frestrictLe₂ (π := fun i : ℕ ↦ Ω ((e i).1)) (Nat.le_succ n) ∘
        prefixSupportMeasurableEquiv (Ω := Ω) e (n + 1) =
      prefixSupportMeasurableEquiv (Ω := Ω) e n ∘
        Finset.restrict₂ (π := fun j : J ↦ Ω j.1) (prefixSupport_mono e n) := by
  -- Proof comment: both sides reindex the same successor-prefix tuple and then delete the last
  -- coordinate, so they agree pointwise on every `i : Iic n`.
  funext x
  funext i
  rfl

/-- The ordered prefix marginals built from the subtype companion
family satisfy the successor restriction identity needed for the countable route. -/
private lemma countablePrefixOrderedMeasure_map_frestrictLe
    (P : ∀ K : Finset I, Measure ((k : K) → Ω k))
    (hP : IsProjectiveMeasureFamily P) {J : Set I} (e : ℕ ≃ J) (n : ℕ) :
    let Psub : ∀ L : Finset J, Measure ((l : L) → Ω l.1) :=
      fun L ↦
        show Measure ((l : L) → Ω l.1) from
          (P (L.map ⟨Subtype.val, Subtype.val_injective⟩)).map
            (pullbackToSubtypeSupport (Ω := Ω) L)
    let μsub : (m : ℕ) → Measure ((j : prefixSupport e m) → Ω j.1) :=
      fun m ↦ Psub (prefixSupport e m)
    let μord : (m : ℕ) → Measure ((i : Finset.Iic m) → Ω ((e i).1)) :=
      fun m ↦ (μsub m).map (prefixSupportMeasurableEquiv (Ω := Ω) e m)
    (μord (n + 1)).map
        (Preorder.frestrictLe₂ (π := fun i : ℕ ↦ Ω ((e i).1)) (Nat.le_succ n)) = μord n := by
  let Psub : ∀ L : Finset J, Measure ((l : L) → Ω l.1) :=
    fun L ↦
      show Measure ((l : L) → Ω l.1) from
        (P (L.map ⟨Subtype.val, Subtype.val_injective⟩)).map
          (pullbackToSubtypeSupport (Ω := Ω) L)
  let μsub : (m : ℕ) → Measure ((j : prefixSupport e m) → Ω j.1) :=
    fun m ↦ Psub (prefixSupport e m)
  let μord : (m : ℕ) → Measure ((i : Finset.Iic m) → Ω ((e i).1)) :=
    fun m ↦ (μsub m).map (prefixSupportMeasurableEquiv (Ω := Ω) e m)
  have hPsub :
      IsProjectiveMeasureFamily (α := fun j : J ↦ Ω j.1) Psub :=
    subtypeProjectiveFamily_of_ambientProjective (Ω := Ω) P hP
  have hprefix :
      μsub n = (μsub (n + 1)).map
        (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) (prefixSupport_mono e n)) := by
    simpa [μsub] using
      hPsub (prefixSupport e (n + 1)) (prefixSupport e n) (prefixSupport_mono e n)
  -- Proof comment: commute the ordered-prefix reindexing with successor restriction and then
  -- apply projectivity of the subtype companion family on the prefix supports.
  calc
    (μord (n + 1)).map
        (Preorder.frestrictLe₂ (π := fun i : ℕ ↦ Ω ((e i).1)) (Nat.le_succ n))
        = (μsub (n + 1)).map
            (Preorder.frestrictLe₂ (π := fun i : ℕ ↦ Ω ((e i).1)) (Nat.le_succ n) ∘
              prefixSupportMeasurableEquiv (Ω := Ω) e (n + 1)) := by
                simpa [μord] using
                  (Measure.map_map
                    (Preorder.measurable_frestrictLe₂ (X := fun i : ℕ ↦ Ω ((e i).1))
                      (Nat.le_succ n))
                    (prefixSupportMeasurableEquiv (Ω := Ω) e (n + 1)).measurable :
                      ((μsub (n + 1)).map
                        (prefixSupportMeasurableEquiv (Ω := Ω) e (n + 1))).map
                          (Preorder.frestrictLe₂
                            (π := fun i : ℕ ↦ Ω ((e i).1)) (Nat.le_succ n)) =
                        _)
    _ = (μsub (n + 1)).map
          (prefixSupportMeasurableEquiv (Ω := Ω) e n ∘
            Finset.restrict₂ (π := fun j : J ↦ Ω j.1) (prefixSupport_mono e n)) := by
              refine Measure.map_congr <| Filter.Eventually.of_forall fun x ↦ ?_
              exact congrFun
                (frestrictLe₂_prefixSupportMeasurableEquiv_succ (Ω := Ω) e n) x
    _ = ((μsub (n + 1)).map
          (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) (prefixSupport_mono e n))).map
          (prefixSupportMeasurableEquiv (Ω := Ω) e n) := by
            simpa using
              (Measure.map_map
                (prefixSupportMeasurableEquiv (Ω := Ω) e n).measurable
                (Finset.measurable_restrict₂ (X := fun j : J ↦ Ω j.1) (prefixSupport_mono e n)) :
                  ((μsub (n + 1)).map
                    (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) (prefixSupport_mono e n))).map
                    (prefixSupportMeasurableEquiv (Ω := Ω) e n) =
                  _).symm
    _ = (μsub n).map (prefixSupportMeasurableEquiv (Ω := Ω) e n) := by
          rw [← hprefix]
    _ = μord n := by
          rfl

/-- Split an ordered successor history into its prefix and last
coordinate. -/
private noncomputable def orderedSuccHistoryMeasurableEquiv
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (n : ℕ) :
    ((i : Finset.Iic (n + 1)) → X i) ≃ᵐ (((i : Finset.Iic n) → X i) × X (n + 1)) :=
  (MeasurableEquiv.IicProdIoc (X := X) (Nat.le_succ n)).symm.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
      (MeasurableEquiv.piSingleton (X := X) n).symm)

/-- The successor-history split records the prefix tuple together with
the last coordinate. -/
@[simp] private lemma orderedSuccHistoryMeasurableEquiv_apply
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (n : ℕ)
    (z : (i : Finset.Iic (n + 1)) → X i) :
    orderedSuccHistoryMeasurableEquiv (X := X) n z =
      (Preorder.frestrictLe₂ (π := X) (Nat.le_succ n) z,
        z ⟨n + 1, Finset.mem_Iic.2 le_rfl⟩) := by
  -- Proof comment: this is the explicit normal form used to compare prefix marginals.
  rfl

/-- Reversing the successor-history split glues the prefix together with
the singleton tail coordinate. -/
@[simp] private lemma orderedSuccHistoryMeasurableEquiv_symm_apply
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] (n : ℕ)
    (z : ((i : Finset.Iic n) → X i) × X (n + 1)) :
    (orderedSuccHistoryMeasurableEquiv (X := X) n).symm z =
      _root_.IicProdIoc (X := X) n (n + 1)
        (z.1, (MeasurableEquiv.piSingleton (X := X) n) z.2) := by
  -- Proof comment: the inverse map first inserts the tail as a singleton family and then glues
  -- it to the prefix via `IicProdIoc`.
  rfl

/-- After splitting the successor law into `(prefix, last)`, its first
marginal is the prescribed prefix law. -/
private lemma orderedSuccPairFst_eq_prefix
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    (muOrd : (n : ℕ) → Measure ((i : Finset.Iic n) → X i))
    (hCompat : ∀ n,
      (muOrd (n + 1)).map (Preorder.frestrictLe₂ (π := X) (Nat.le_succ n)) = muOrd n)
    (n : ℕ) :
    ((muOrd (n + 1)).map (orderedSuccHistoryMeasurableEquiv (X := X) n)).fst = muOrd n := by
  have hcomp :
      Prod.fst ∘ orderedSuccHistoryMeasurableEquiv (X := X) n =
        Preorder.frestrictLe₂ (π := X) (Nat.le_succ n) := by
    funext z
    simp [Function.comp, orderedSuccHistoryMeasurableEquiv_apply]
  -- Proof comment: the first projection of the split successor law is exactly the stored prefix
  -- restriction, so compatibility gives the desired marginal identity.
  rw [Measure.fst, Measure.map_map measurable_fst
    (orderedSuccHistoryMeasurableEquiv (X := X) n).measurable, hcomp, hCompat n]

/-- Every coordinate space `X n` is nonempty because the ordered prefix
law on `Iic n` is a probability measure. -/
private lemma orderedCoordinateNonempty
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    (muOrd : (n : ℕ) → Measure ((i : Finset.Iic n) → X i))
    [∀ n, IsProbabilityMeasure (muOrd n)] (n : ℕ) : Nonempty (X n) := by
  exact (nonempty_of_isProbabilityMeasure (muOrd n)).map
    (fun x ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩)

/-- Probability laws on the finite prefixes of an ℕ-indexed family of standard Borel
spaces extend to the full product if each successor law restricts to the preceding law. -/
lemma exists_measure_map_frestrictLe
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, StandardBorelSpace (X n)]
    (muOrd : (n : ℕ) → Measure ((i : Finset.Iic n) → X i))
    [∀ n, IsProbabilityMeasure (muOrd n)]
    (hCompat : ∀ n,
      (muOrd (n + 1)).map (Preorder.frestrictLe₂ (π := X) (Nat.le_succ n)) = muOrd n) :
    ∃ muInf : Measure ((n : ℕ) → X n), ∀ n, muInf.map (Preorder.frestrictLe n) = muOrd n := by
  -- Local instance justification (proof-local temporary data): Prefix laws give nonempty coordinates, required to form the conditional kernels.
  letI : ∀ n, Nonempty (X n) := fun n ↦ orderedCoordinateNonempty (muOrd := muOrd) n
  let μ0 : Measure (X 0) :=
    (muOrd 0).map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i))
  let ρ : (n : ℕ) → Measure (((i : Finset.Iic n) → X i) × X (n + 1)) :=
    fun n ↦ (muOrd (n + 1)).map (orderedSuccHistoryMeasurableEquiv (X := X) n)
  let κ : (n : ℕ) → Kernel ((i : Finset.Iic n) → X i) (X (n + 1)) :=
    fun n ↦ (ρ n).condKernel
  -- Local instance justification (proof-local temporary data): The trajectory existence theorem requires the initial pushforward to be a probability measure.
  haveI : IsProbabilityMeasure μ0 := by
    -- Proof comment: the initial law is a measurable pushforward of the probability measure
    -- `muOrd 0`, so it is again a probability measure.
    exact Measure.isProbabilityMeasure_map
      ((MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).measurable.aemeasurable)
  -- Local instance justification (proof-local temporary data): The trajectory construction requires the Markov law for each conditional kernel of a successor law.
  haveI : ∀ n, IsMarkovKernel (κ n) := fun n ↦ by
    dsimp [κ]
    infer_instance
  have hμ0 :
      μ0.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm = muOrd 0 := by
    -- Proof comment: the initial one-coordinate law is defined by transporting `muOrd 0` through
    -- the unique-index measurable equivalence, so mapping back recovers the original measure.
    calc
      μ0.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm
          = (muOrd 0).map
              ((MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm ∘
                (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i))) := by
                exact Measure.map_map
                  ((MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm.measurable)
                  (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).measurable
                  (μ := muOrd 0)
      _ = (muOrd 0).map id := by
            congr
            funext x
            exact (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm_apply_apply x
      _ = muOrd 0 := by
            rw [Measure.map_id]
  have hstep :
      ∀ n, ProbabilityTheory.Kernel.partialTraj κ n (n + 1) ∘ₘ muOrd n = muOrd (n + 1) := by
    intro n
    have hcompProd :
        muOrd n ⊗ₘ κ n = ρ n := by
      -- Proof comment: disintegrate the split successor law `ρ n`; its first marginal is `muOrd n`
      -- by compatibility, so the composition-product form is exactly `muOrd n ⊗ₘ κ n`.
      rw [← orderedSuccPairFst_eq_prefix (muOrd := muOrd) hCompat n]
      simpa [κ] using (ρ n).disintegrate ((ρ n).condKernel)
    have hcompose :
        _root_.IicProdIoc (X := X) n (n + 1) ∘
            Prod.map id (MeasurableEquiv.piSingleton (X := X) n) =
          (orderedSuccHistoryMeasurableEquiv (X := X) n).symm := by
      funext z
      cases z
      rfl
    -- Proof comment: rewrite the one-step partial trajectory as the split composition-product,
    -- then collapse it back to the original successor law using disintegration of `ρ n`.
    calc
      ProbabilityTheory.Kernel.partialTraj κ n (n + 1) ∘ₘ muOrd n
          = (((Kernel.id ×ₖ ((κ n).map (MeasurableEquiv.piSingleton (X := X) n))).map
                (_root_.IicProdIoc (X := X) n (n + 1))) ∘ₘ muOrd n) := by
              rw [ProbabilityTheory.Kernel.partialTraj_succ_self]
      _ = (((Kernel.id ×ₖ ((κ n).map (MeasurableEquiv.piSingleton (X := X) n))) ∘ₘ
            muOrd n)).map (_root_.IicProdIoc (X := X) n (n + 1)) := by
              rw [← Measure.map_comp (μ := muOrd n)
                (κ := Kernel.id ×ₖ ((κ n).map (MeasurableEquiv.piSingleton (X := X) n)))
                measurable_IicProdIoc]
      _ = (muOrd n ⊗ₘ (κ n).map (MeasurableEquiv.piSingleton (X := X) n)).map
            (_root_.IicProdIoc (X := X) n (n + 1)) := by
              rw [← Measure.compProd_eq_comp_prod]
      _ = ((muOrd n ⊗ₘ κ n).map
            (Prod.map id (MeasurableEquiv.piSingleton (X := X) n))).map
            (_root_.IicProdIoc (X := X) n (n + 1)) := by
              rw [Measure.compProd_map (μ := muOrd n) (κ := κ n)
                (MeasurableEquiv.piSingleton (X := X) n).measurable]
      _ = (muOrd n ⊗ₘ κ n).map ((orderedSuccHistoryMeasurableEquiv (X := X) n).symm) := by
            rw [Measure.map_map measurable_IicProdIoc
              (measurable_id.prodMap
                (MeasurableEquiv.piSingleton (X := X) n).measurable)]
            exact congrArg (fun f ↦ (muOrd n ⊗ₘ κ n).map f) hcompose
      _ = (ρ n).map ((orderedSuccHistoryMeasurableEquiv (X := X) n).symm) := by
            rw [hcompProd]
      _ = muOrd (n + 1) := by
            simpa [ρ] using
              (Measure.map_map
                ((orderedSuccHistoryMeasurableEquiv (X := X) n).symm.measurable)
                (orderedSuccHistoryMeasurableEquiv (X := X) n).measurable
                (μ := muOrd (n + 1)))
  have hpartial :
      ∀ n,
        ProbabilityTheory.Kernel.partialTraj κ 0 n ∘ₘ
          μ0.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm = muOrd n := by
    intro n
    induction n with
    | zero =>
        -- Proof comment: at level `0`, `partialTraj` is the identity kernel, so the claim is
        -- exactly the normalization of the transported initial law.
        rw [ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp]
        exact hμ0
    | succ n ih =>
        -- Proof comment: factor the successor finite-dimensional law through the one-step
        -- extension at level `n`, then use the already identified one-step measure `hstep n`.
        calc
          ProbabilityTheory.Kernel.partialTraj κ 0 (n + 1) ∘ₘ
              μ0.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm
              = (ProbabilityTheory.Kernel.partialTraj κ n (n + 1) ∘ₖ
                  ProbabilityTheory.Kernel.partialTraj κ 0 n) ∘ₘ
                    μ0.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm := by
                      rw [ProbabilityTheory.Kernel.partialTraj_succ_eq_comp (κ := κ)
                        (Nat.zero_le n)]
          _ = ProbabilityTheory.Kernel.partialTraj κ n (n + 1) ∘ₘ
                (ProbabilityTheory.Kernel.partialTraj κ 0 n ∘ₘ
                  μ0.map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)).symm) := by
                    rw [Measure.comp_assoc]
          _ = ProbabilityTheory.Kernel.partialTraj κ n (n + 1) ∘ₘ muOrd n := by
                rw [ih]
          _ = muOrd (n + 1) := hstep n
  rcases
      ProbabilityTheory.Kernel.existsUnique_probabilityMeasure_map_frestrictLe
        (X := X) (μ₀ := μ0) (κ := κ) with ⟨muInf, hmuInf, _⟩
  refine ⟨muInf, ?_⟩
  intro n
  exact (hmuInf.2 n).trans (hpartial n)

/-- Every finite subsystem of a countable support is contained in a
sufficiently long enumerated prefix support. -/
private lemma subset_prefixSupport_sup_image_symm
    {J : Set I} (e : ℕ ≃ J) (L : Finset J) :
    L ⊆ prefixSupport e ((L.image e.symm).sup (fun m : ℕ ↦ m)) := by
  intro j hj
  -- Proof comment: the index `e.symm j` appears in the image `L.image e.symm`, so the supremum
  -- of that finite set yields a prefix support large enough to contain `j`.
  have hmem : e.symm j ∈ L.image (fun k : J ↦ e.symm k) := by
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
  exact Finset.mem_map.2
    ⟨⟨e.symm j, Finset.mem_Iic.2 (Finset.le_sup (f := fun m : ℕ ↦ m) hmem)⟩,
      Finset.mem_univ _, by
        change e (e.symm j) = j
        exact e.apply_symm_apply j⟩

/-- Ambient probability measures realizing the prescribed finite marginals on each
countable support give a projective limit on the full product. -/
lemma exists_projectiveLimit_of_countable_ambientMarginals
    (P : ∀ J : Finset I, Measure ((j : J) → Ω j))
    [∀ J : Finset I, IsProbabilityMeasure (P J)]
    (hOwner : ∀ J : Set I, J.Countable →
      ∃ ν : Measure ((i : I) → Ω i), IsAmbientMarginal (Ω := Ω) P J ν) :
    ∃ μ : Measure ((i : I) → Ω i), IsProjectiveLimit μ P := by
  classical
  let owner : ∀ J : Set I, J.Countable → Measure ((i : I) → Ω i) :=
    fun J hJ ↦ Classical.choose (hOwner J hJ)
  have howner :
      ∀ J : Set I, ∀ hJ : J.Countable, IsAmbientMarginal (Ω := Ω) P J (owner J hJ) := by
    intro J hJ
    exact Classical.choose_spec (hOwner J hJ)
  have owner_eq_of_measurableSupport :
      ∀ {A : Set ((i : I) → Ω i)} {J U : Set I} (hJ : J.Countable) (hU : U.Countable),
        MeasurableSet[cylinderEvents J] A → MeasurableSet[cylinderEvents U] A →
          owner J hJ A = owner U hU A := by
    intro A J U hJ hU hAJ hAU
    let W : Set I := J ∪ U
    have hJW : J ⊆ W := by
      intro i hi
      exact Or.inl hi
    have hUW : U ⊆ W := by
      intro i hi
      exact Or.inr hi
    have hW : W.Countable := hJ.union hU
    have hAWJ : MeasurableSet[cylinderEvents W] A :=
      cylinderEvents_mono hJW A hAJ
    have hAWU : MeasurableSet[cylinderEvents W] A :=
      cylinderEvents_mono hUW A hAU
    calc
      owner J hJ A = owner W hW A := by
        exact (howner J hJ).eq_on_cylinderEvents_of_subset hJW (howner W hW) hAJ
      _ = owner U hU A := by
        symm
        exact (howner U hU).eq_on_cylinderEvents_of_subset hUW (howner W hW) hAU
  let m : (A : Set ((i : I) → Ω i)) → MeasurableSet A → ENNReal :=
    fun A hA ↦
      let data : Set I :=
        Classical.choose (MeasureTheory.measurableSet_pi_iff_exists_countable_cylinderEvents.mp hA)
      let hdata : data.Countable ∧ MeasurableSet[cylinderEvents data] A :=
        Classical.choose_spec (MeasureTheory.measurableSet_pi_iff_exists_countable_cylinderEvents.mp hA)
      owner data hdata.1 A
  have hm_eq_owner :
      ∀ {A : Set ((i : I) → Ω i)} (hA : MeasurableSet A) {J : Set I} (hJ : J.Countable),
        MeasurableSet[cylinderEvents J] A → m A hA = owner J hJ A := by
    intro A hA J hJ hAJ
    let data : Set I := Classical.choose (MeasureTheory.measurableSet_pi_iff_exists_countable_cylinderEvents.mp hA)
    let hdata :
        data.Countable ∧ MeasurableSet[cylinderEvents data] A :=
      Classical.choose_spec (MeasureTheory.measurableSet_pi_iff_exists_countable_cylinderEvents.mp hA)
    simpa [m, data, hdata] using
      (owner_eq_of_measurableSupport (J := data) (U := J) (hdata.left) hJ (hdata.right) hAJ)
  have hm0 : m ∅ MeasurableSet.empty = 0 := by
    -- Proof comment: evaluate the glued set function on the empty countable support.
    let hEmpty : (∅ : Set I).Countable := by simp
    have hEmptyMeas : MeasurableSet[cylinderEvents (∅ : Set I)] (∅ : Set ((i : I) → Ω i)) := by
      simp
    rw [hm_eq_owner MeasurableSet.empty hEmpty hEmptyMeas]
    simp
  have hmU :
      ∀ ⦃f : ℕ → Set ((i : I) → Ω i)⦄ (hf : ∀ i, MeasurableSet (f i)),
        Pairwise (fun i j ↦ Disjoint (f i) (f j)) →
          m (⋃ i, f i) (MeasurableSet.iUnion hf) = ∑' i, m (f i) (hf i) := by
    intro f hf hDisj
    have hCountableSupport :
        ∀ n, ∃ J : Set I, J.Countable ∧ MeasurableSet[cylinderEvents J] (f n) := by
      intro n
      exact MeasureTheory.measurableSet_pi_iff_exists_countable_cylinderEvents.mp (hf n)
    rcases exists_countable_cylinderSupport_forall (Ω := Ω) f hCountableSupport with
      ⟨J, hJ, hJmeas⟩
    calc
      m (⋃ n, f n) (MeasurableSet.iUnion hf) = owner J hJ (⋃ n, f n) := by
        exact hm_eq_owner (MeasurableSet.iUnion hf) hJ (MeasurableSet.iUnion hJmeas)
      _ = ∑' n, owner J hJ (f n) := by
        simpa using (MeasureTheory.measure_iUnion (μ := owner J hJ) hDisj hf)
      _ = ∑' n, m (f n) (hf n) := by
        congr with n
        symm
        exact hm_eq_owner (hf n) hJ (hJmeas n)
  refine ⟨Measure.ofMeasurable m hm0 hmU, ?_⟩
  intro K
  ext S hS
  have hCylinder :
      MeasurableSet (cylinder K S) :=
    MeasurableSet.of_mem_measurableCylinders (cylinder_mem_measurableCylinders K S hS)
  have hCylinderSupport :
      MeasurableSet[cylinderEvents (X := Ω) (K : Set I)] (cylinder K S) :=
    measurableSet_cylinderEvents_cylinder (Ω := Ω) K hS
  have hKCountable : ((K : Set I)).Countable := K.countable_toSet
  -- Proof comment: the glued measure agrees with the owner on the finite support `K`, so its
  -- finite marginal on the cylinder is exactly the prescribed measure `P K`.
  rw [Measure.map_apply (Finset.measurable_restrict K) hS]
  calc
    (Measure.ofMeasurable m hm0 hmU) (K.restrict ⁻¹' S) = m (cylinder K S) hCylinder := by
      simpa [MeasureTheory.cylinder] using
        (Measure.ofMeasurable_apply (m := m) (m0 := hm0) (mU := hmU) (cylinder K S) hCylinder)
    _ = owner (K : Set I) hKCountable (cylinder K S) := by
      exact hm_eq_owner hCylinder hKCountable hCylinderSupport
    _ = P K S := by
      simpa using (howner (K : Set I) hKCountable).measure_cylinder (by intro i hi; simpa using hi)
        hS

variable [∀ i, StandardBorelSpace (Ω i)] in
/-- A projective family of finite-dimensional probability measures on standard Borel spaces
has an ambient probability measure realizing the prescribed marginals on any countable
set of coordinates. -/
lemma exists_ambientMarginal_of_countable
    (P : ∀ J : Finset I, Measure ((j : J) → Ω j))
    [∀ J : Finset I, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) (J : Set I) (hJ : J.Countable) :
    ∃ ν : Measure ((i : I) → Ω i), IsAmbientMarginal (Ω := Ω) P J ν := by
  classical
  by_cases hFinite : J.Finite
  · -- Proof comment: the finite-support case is immediate from the single prescribed marginal on
    -- that finite support.
    exact exists_ambientMarginal_of_finite (Ω := Ω) P hP hFinite
  ·
    -- Local instance justification (proof-local temporary data): the singleton marginals give the nonempty coordinates required by the ambient extension map.
    letI : ∀ i, Nonempty (Ω i) := fun i ↦ coordinateNonempty (Ω := Ω) P i
    -- Local instance justification (proof-local temporary data): The support countability hypothesis supplies the countability instance for the enumeration equivalence.
    haveI : Countable J := hJ.to_subtype
    have hJInfinite : J.Infinite := by
      simpa using hFinite
    -- Local instance justification (proof-local temporary data): The infinite support branch supplies the infinitude instance for the enumeration equivalence.
    letI : Infinite J := Set.infinite_coe_iff.mpr hJInfinite
    let e : ℕ ≃ J := Classical.choice (nonempty_equiv_of_countable (α := ℕ) (β := J))
    let Psub : ∀ L : Finset J, Measure ((l : L) → Ω l.1) :=
      fun L ↦
        show Measure ((l : L) → Ω l.1) from
          (P (L.map ⟨Subtype.val, Subtype.val_injective⟩)).map
            (pullbackToSubtypeSupport (Ω := Ω) L)
    let μsub : (m : ℕ) → Measure ((j : prefixSupport e m) → Ω j.1) :=
      fun m ↦ Psub (prefixSupport e m)
    -- Local instance justification (proof-local temporary data): The subtype prefix probability law is needed for its pushforward to the ordered prefix.
    haveI : ∀ m, IsProbabilityMeasure (μsub m) := fun m ↦ by
      exact Measure.isProbabilityMeasure_map
        ((measurable_pullbackToSubtypeSupport (Ω := Ω) (prefixSupport e m)).aemeasurable)
    let μord : (m : ℕ) → Measure ((i : Finset.Iic m) → Ω ((e i).1)) :=
      fun m ↦ (μsub m).map (prefixSupportMeasurableEquiv (Ω := Ω) e m)
    -- Local instance justification (proof-local temporary data): The sequence extension theorem needs probability of each reindexed prefix law.
    haveI : ∀ m, IsProbabilityMeasure (μord m) := fun m ↦ by
      exact Measure.isProbabilityMeasure_map
        ((prefixSupportMeasurableEquiv (Ω := Ω) e m).measurable.aemeasurable)
    have hμordCompat :
        ∀ n,
          (μord (n + 1)).map
              (Preorder.frestrictLe₂ (π := fun i : ℕ ↦ Ω ((e i).1)) (Nat.le_succ n)) =
            μord n := by
      intro n
      simpa [μsub, μord, Psub] using
        countablePrefixOrderedMeasure_map_frestrictLe (Ω := Ω) P hP e n
    rcases
        exists_measure_map_frestrictLe
          (X := fun n : ℕ ↦ Ω ((e n).1)) μord hμordCompat with ⟨muInf, hmuInf⟩
    let μJ : Measure ((j : J) → Ω j.1) :=
      muInf.map (MeasurableEquiv.piCongrLeft (fun j : J ↦ Ω j.1) e)
    have hPsub :
        IsProjectiveMeasureFamily (α := fun j : J ↦ Ω j.1) Psub :=
      subtypeProjectiveFamily_of_ambientProjective (Ω := Ω) P hP
    have hμJPrefix :
        ∀ n, μJ.map ((prefixSupport e n).restrict) = Psub (prefixSupport e n) := by
      intro n
      -- Proof comment: rewrite the subtype-prefix marginal of `μJ` through the `ℕ`-indexed limit
      -- `muInf`, commute restriction with reindexing, and then map back across the
      -- prefix-support measurable equivalence.
      calc
        μJ.map ((prefixSupport e n).restrict)
            = muInf.map
                ((prefixSupport e n).restrict ∘
                  (MeasurableEquiv.piCongrLeft (fun j : J ↦ Ω j.1) e)) := by
                simpa [μJ] using
                  (Measure.map_map
                    (Finset.measurable_restrict (prefixSupport e n))
                    ((MeasurableEquiv.piCongrLeft (fun j : J ↦ Ω j.1) e).measurable)
                    (μ := muInf))
        _ = muInf.map
              ((prefixSupportMeasurableEquiv (Ω := Ω) e n).symm ∘
                Preorder.frestrictLe (π := fun i : ℕ ↦ Ω ((e i).1)) n) := by
              rw [prefixSupportRestrict_comp_reindex_symm (Ω := Ω) e n]
        _ = (muInf.map (Preorder.frestrictLe (π := fun i : ℕ ↦ Ω ((e i).1)) n)).map
              (prefixSupportMeasurableEquiv (Ω := Ω) e n).symm := by
              symm
              simpa using
                (Measure.map_map
                  ((prefixSupportMeasurableEquiv (Ω := Ω) e n).symm.measurable)
                  (Preorder.measurable_frestrictLe (X := fun i : ℕ ↦ Ω ((e i).1)) n)
                  (μ := muInf))
        _ = (μord n).map (prefixSupportMeasurableEquiv (Ω := Ω) e n).symm := by
              rw [hmuInf n]
        _ = μsub n := by
              simpa [μord] using
                (Measure.map_map
                  ((prefixSupportMeasurableEquiv (Ω := Ω) e n).symm.measurable)
                  ((prefixSupportMeasurableEquiv (Ω := Ω) e n).measurable)
                  (μ := μsub n))
        _ = Psub (prefixSupport e n) := by
              rfl
    have hμJFinite :
        ∀ L : Finset J, μJ.map L.restrict = Psub L := by
      intro L
      let n : ℕ := (L.image e.symm).sup (fun m : ℕ ↦ m)
      have hL : L ⊆ prefixSupport e n := by
        simpa [n] using subset_prefixSupport_sup_image_symm e L
      let rPrefix : ((j : J) → Ω j.1) → ((j : prefixSupport e n) → Ω j.1) :=
        (prefixSupport e n).restrict
      let rL : ((j : J) → Ω j.1) → ((l : L) → Ω l.1) := L.restrict
      have hrestrict :
          Finset.restrict₂ (π := fun j : J ↦ Ω j.1) hL ∘
              rPrefix =
            rL := by
        funext x
        funext l
        rfl
      -- Proof comment: enlarge `L` to a long enough enumerated prefix, apply the prefix marginal
      -- identity there, and then descend back to `L` by projectivity of `Psub`.
      calc
        μJ.map rL
            = (μJ.map rPrefix).map
                (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) hL) := by
                  symm
                  calc
                    (μJ.map rPrefix).map
                        (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) hL)
                        = μJ.map
                            (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) hL ∘
                              rPrefix) := by
                                simpa using
                                  (Measure.map_map
                                    (Finset.measurable_restrict₂
                                      (X := fun j : J ↦ Ω j.1) hL)
                                    (Finset.measurable_restrict (prefixSupport e n))
                                    (μ := μJ))
                    _ = μJ.map rL := by
                          exact congrArg (fun f ↦ μJ.map f) hrestrict
        _ = (Psub (prefixSupport e n)).map
              (Finset.restrict₂ (π := fun j : J ↦ Ω j.1) hL) := by
              rw [hμJPrefix n]
        _ = Psub L := by
              symm
              exact hPsub (prefixSupport e n) L hL
    -- Local instance justification (proof-local temporary data): The time-zero marginal gives total mass one, needed to push forward the full sequence law as a probability measure.
    haveI : IsProbabilityMeasure muInf := by
      refine ⟨?_⟩
      have hmuInf0 :
          (muInf.map (Preorder.frestrictLe (π := fun i : ℕ ↦ Ω ((e i).1)) 0)) Set.univ = 1 := by
        calc
          (muInf.map (Preorder.frestrictLe (π := fun i : ℕ ↦ Ω ((e i).1)) 0)) Set.univ
              = (μord 0) Set.univ := by
                  exact congrArg
                    (fun ν : Measure ((i : Finset.Iic 0) → Ω ((e i).1)) ↦ ν Set.univ)
                    (hmuInf 0)
          _ = 1 := by
                simp
      rw [Measure.map_apply
        (Preorder.measurable_frestrictLe (X := fun i : ℕ ↦ Ω ((e i).1)) 0)
        MeasurableSet.univ, Set.preimage_univ] at hmuInf0
      simpa using hmuInf0
    -- Local instance justification (proof-local temporary data): The enumerated law transports to a probability measure on the restricted product, needed for its ambient pushforward.
    haveI : IsProbabilityMeasure μJ :=
      Measure.isProbabilityMeasure_map
        (((MeasurableEquiv.piCongrLeft (fun j : J ↦ Ω j.1) e).measurable).aemeasurable)
    letI : DecidablePred J := fun i ↦ Classical.propDecidable (J i)
    let ν : Measure ((i : I) → Ω i) :=
      μJ.map (extendCoordinates (Ω := Ω) J)
    refine ⟨ν, ⟨?_, ?_⟩⟩
    · exact Measure.isProbabilityMeasure_map
        ((measurable_extendCoordinates (Ω := Ω) J).aemeasurable)
    · intro K hK
      let L : Finset J := K.preimage Subtype.val Subtype.val_injective.injOn
      have hLmapK : L.map ⟨Subtype.val, Subtype.val_injective⟩ = K := by
        apply Finset.ext
        intro i
        constructor
        · intro hi
          rcases Finset.mem_map.1 hi with ⟨j, hj, rfl⟩
          exact Finset.mem_preimage.1 hj
        · intro hi
          refine Finset.mem_map.2 ?_
          refine ⟨⟨i, hK hi⟩, ?_, rfl⟩
          exact Finset.mem_preimage.2 hi
      have htransport :
          finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L ∘
              (L.restrict : ((j : J) → Ω j.1) → ((l : L) → Ω l.1)) =
            (L.map ⟨Subtype.val, Subtype.val_injective⟩).restrict ∘
              extendCoordinates (Ω := Ω) J := by
        exact finiteSubtypeSupportMeasurableEquiv_comp_restrict_extendCoordinates
          (Ω := Ω) L
      have hpull :
          pullbackToSubtypeSupport (Ω := Ω) L =
            (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L).symm := by
        funext x
        funext l
        symm
        exact finiteSubtypeSupportMeasurableEquiv_symm_apply (Ω := Ω) L x l
      -- Proof comment: lift the ambient finite support `K` to the subtype support `L`, identify
      -- the ambient restriction of `ν` with the transported subtype restriction of `μJ`, and then
      -- cancel the finite-support measurable equivalence against its inverse in the definition of
      -- `Psub L`.
      rw [← hLmapK]
      calc
        ν.map (L.map ⟨Subtype.val, Subtype.val_injective⟩).restrict
            = ((μJ.map
                (L.restrict : ((j : J) → Ω j.1) → ((l : L) → Ω l.1))).map
                  (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L)) := by
                calc
                  ν.map (L.map ⟨Subtype.val, Subtype.val_injective⟩).restrict
                      = μJ.map
                          ((L.map ⟨Subtype.val, Subtype.val_injective⟩).restrict ∘
                            extendCoordinates (Ω := Ω) J) := by
                              simpa [ν] using
                                (Measure.map_map
                                  (Finset.measurable_restrict
                                    (L.map ⟨Subtype.val, Subtype.val_injective⟩))
                                  (measurable_extendCoordinates (Ω := Ω) J)
                                  (μ := μJ))
                  _ = μJ.map
                        (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L ∘
                          (L.restrict : ((j : J) → Ω j.1) → ((l : L) → Ω l.1))) := by
                        exact congrArg (fun f ↦ μJ.map f) htransport.symm
                  _ = ((μJ.map
                          (L.restrict : ((j : J) → Ω j.1) → ((l : L) → Ω l.1))).map
                            (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L)) := by
                        symm
                        simpa using
                          (Measure.map_map
                            (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L).measurable
                            (Finset.measurable_restrict (X := fun j : J ↦ Ω j.1) L)
                            (μ := μJ))
        _ = (Psub L).map (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L) := by
              rw [hμJFinite L]
        _ = (((P (L.map ⟨Subtype.val, Subtype.val_injective⟩)).map
              (pullbackToSubtypeSupport (Ω := Ω) L)).map
              (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L)) := by
                rfl
        _ = ((P (L.map ⟨Subtype.val, Subtype.val_injective⟩)).map
              (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L).symm).map
              (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L) := by
                rw [hpull]
        _ = (P (L.map ⟨Subtype.val, Subtype.val_injective⟩)).map
              (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L ∘
                (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L).symm) := by
                rw [Measure.map_map
                  (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L).measurable
                  ((finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L).symm.measurable)]
        _ = (P (L.map ⟨Subtype.val, Subtype.val_injective⟩)).map id := by
              congr
              funext x
              exact (finiteSubtypeSupportMeasurableEquiv (Ω := Ω) L).apply_symm_apply x
        _ = P (L.map ⟨Subtype.val, Subtype.val_injective⟩) := by
              rw [Measure.map_id]

end MeasureTheory

section

variable {I : Type u} {Ω : I → Type v}
variable [∀ i, MeasurableSpace (Ω i)] [∀ i, StandardBorelSpace (Ω i)]

/-- Kolmogorov extension for an arbitrary dependent family of standard Borel spaces. A
projective family of finite-dimensional probability laws has a projective limit on the full product. -/
theorem exists_projectiveLimit_of_isProjectiveMeasureFamily
    (P : ∀ J : Finset I, Measure ((j : J) → Ω j))
    [∀ J : Finset I, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃ μ : Measure ((i : I) → Ω i), IsProjectiveLimit μ P := by
  exact exists_projectiveLimit_of_countable_ambientMarginals (Ω := Ω) P
    (fun J hJ ↦ exists_ambientMarginal_of_countable (Ω := Ω) (P := P) hP J hJ)

/-- A projective family of finite-dimensional probability laws on standard Borel spaces
has a unique projective limit on the full product. -/
theorem existsUnique_projectiveLimit_of_isProjectiveMeasureFamily
    (P : ∀ J : Finset I, Measure ((j : J) → Ω j))
    [∀ J : Finset I, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃! μ : Measure ((i : I) → Ω i), IsProjectiveLimit μ P := by
  rcases exists_projectiveLimit_of_isProjectiveMeasureFamily (P := P) hP with ⟨μ, hμ⟩
  refine ⟨μ, hμ, ?_⟩
  intro ν hν
  exact (IsProjectiveLimit.unique hμ hν).symm

/-- For a countable family of standard Borel coordinate spaces, a projective family of
finite-dimensional probability measures extends to a unique probability measure on the full
product with the prescribed finite-coordinate marginals. -/
theorem MeasureTheory.existsUnique_probabilityProjectiveLimit_of_countable
    [Countable I]
    (P : ∀ J : Finset I, Measure ((j : J) → Ω j)) [∀ J : Finset I, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃! μ : Measure ((i : I) → Ω i), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  rcases _root_.existsUnique_projectiveLimit_of_isProjectiveMeasureFamily P hP with
    ⟨μ, hμ, hμ_unique⟩
  refine ⟨μ, ⟨hμ.isProbabilityMeasure, hμ⟩, ?_⟩
  intro ν hν
  exact hμ_unique ν hν.2

end
