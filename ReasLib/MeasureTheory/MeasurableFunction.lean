/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Measurable functions on subsets of Euclidean space

Facts about preimages of subsets of a finite-dimensional Euclidean space under functions
defined on a subset of that space, relating continuity and Lebesgue null-measurability.
-/

namespace MeasureTheory

/-- If a subset `Ω` of a finite-dimensional Euclidean space is null-measurable and a function
`f : Ω → EuclideanSpace ℝ (Fin m)` is continuous for the subspace topology on `Ω`, then for
every measurable set `B` in the codomain, the set `Subtype.val '' (f ⁻¹' B)` in the ambient
space is null-measurable. -/
public theorem continuous_preimage_borel_nullMeasurable
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    {f : Ω → EuclideanSpace ℝ (Fin m)} (hf : Continuous f) :
    ∀ B : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet B →
      MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' B))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  intro B hB
  exact MeasureTheory.Measure.MeasurableSet.nullMeasurableSet_subtype_coe hΩ
    (hf.measurable hB)

/-- Let `Ω` be null-measurable for `μ`. If the preimages under `f : Ω → β` of
all generators in `C` have null-measurable images under the subtype inclusion,
then so do the preimages of all sets measurable in the generated σ-algebra. -/
public theorem nullMeasurableSet_subtype_image_preimage_of_generateFrom
    {α β : Type*} [MeasurableSpace α] (μ : Measure α) {Ω : Set α} {f : Ω → β}
    {C : Set (Set β)} (hΩ : NullMeasurableSet Ω μ)
    (hC : ∀ V ∈ C, NullMeasurableSet (Subtype.val '' (f ⁻¹' V)) μ)
    {V : Set β} (hV : @MeasurableSet β (MeasurableSpace.generateFrom C) V) :
    NullMeasurableSet (Subtype.val '' (f ⁻¹' V)) μ := by
  refine MeasurableSpace.generateFrom_induction C
    (fun W _ => NullMeasurableSet (Subtype.val '' (f ⁻¹' W)) μ) ?_ ?_ ?_ ?_ V hV
  · exact fun W hWC _ => hC W hWC
  · simpa only [Set.preimage_empty, Set.image_empty] using
      (nullMeasurableSet_empty : NullMeasurableSet (∅ : Set α) μ)
  · intro W _ hW
    rw [Set.preimage_compl, Set.image_compl_eq_range_sdiff_image Subtype.val_injective,
      Subtype.range_val]
    exact hΩ.diff hW
  · intro W _ hW
    rw [Set.preimage_iUnion, Set.image_iUnion]
    exact NullMeasurableSet.iUnion hW

open scoped MeasureTheory

/-- A function continuous within a measurable set at almost every point for the restricted measure
is almost everywhere measurable for that measure. -/
public theorem aemeasurable_restrict_of_ae_continuousWithinAt
    {α β : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace β] [BorelSpace β]
    {μ : Measure α} {s : Set α} {f : α → β} (hs : MeasurableSet s)
    (hf : ∀ᵐ x ∂μ.restrict s, ContinuousWithinAt f s x) :
    AEMeasurable f (μ.restrict s) := by
  obtain ⟨U, hbadU, hU, hU_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hf)
  -- The measurable part outside the null exceptional set is a continuity set for the restriction.
  have hCont : ContinuousOn f (s \ U) := by
    intro x hx
    exact (not_not.mp (fun h => hx.2 (hbadU h))).mono Set.sdiff_subset
  have hOutside : ∀ᵐ x ∂μ.restrict s, x ∉ U := compl_mem_ae_iff.2 hU_null
  have hFull : s \ U =ᵐ[μ.restrict s] s := by
    filter_upwards [hOutside] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hMeas := hCont.aemeasurable (μ := μ.restrict s) (hs.diff hU)
  have hRestrict : (μ.restrict s).restrict (s \ U) = μ.restrict s :=
    (Measure.restrict_congr_set hFull).trans (Measure.restrict_restrict_of_subset (fun _ hx ↦ hx))
  exact hRestrict ▸ hMeas

end MeasureTheory


public section

/-- A function on a null-measurable Euclidean subset is Lebesgue measurable when every open codomain preimage has a null-measurable ambient representative. -/
def IsLebesgueMeasurableFunction (n m : ℕ)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : Ω → EuclideanSpace ℝ (Fin m)) : Prop :=
  MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
    ∀ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V →
      ∃ E : Set (EuclideanSpace ℝ (Fin n)),
        MeasureTheory.NullMeasurableSet E
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) ∧
          Subtype.val '' (f ⁻¹' V) = Ω ∩ E

/-- A measurable map on a Euclidean subset with values in an open Euclidean subtype remains
Lebesgue measurable after composition with a continuous Euclidean-valued map on that subtype. -/
lemma IsLebesgueMeasurableFunction.comp_continuous_openSubtype
    {n m p : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {W : Set (EuclideanSpace ℝ (Fin m))} (hW : IsOpen W)
    {f : Ω → W}
    (hf : IsLebesgueMeasurableFunction n m Ω
      (fun x => (f x : EuclideanSpace ℝ (Fin m))))
    {g : W → EuclideanSpace ℝ (Fin p)} (hg : Continuous g) :
    IsLebesgueMeasurableFunction n p Ω (fun x => g (f x)) := by
  refine ⟨hf.1, ?_⟩
  intro V hV
  obtain ⟨E, hE, hEq⟩ :=
    hf.2 (Subtype.val '' (g ⁻¹' V)) (hW.isOpenMap_subtype_val _ (hV.preimage hg))
  refine ⟨E, hE, ?_⟩
  change Subtype.val '' (f ⁻¹' (g ⁻¹' V)) = Ω ∩ E
  rw [← Set.preimage_image_eq (g ⁻¹' V) Subtype.val_injective]
  exact hEq

/-- A real-valued function on Euclidean space is almost everywhere measurable for volume
if it agrees with an almost everywhere measurable function outside a set of volume zero. -/
theorem AEMeasurable.of_eq_outside_nullSet
    {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : AEMeasurable f
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hfg : ∃ A : Set (EuclideanSpace ℝ (Fin n)),
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) A = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin n), x ∉ A → f x = g x) :
    AEMeasurable g
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨A, hA, hEq⟩ := hfg
  have hOutside : ∀ᵐ x ∂(MeasureTheory.volume : MeasureTheory.Measure
      (EuclideanSpace ℝ (Fin n))), x ∉ A :=
    MeasureTheory.compl_mem_ae_iff.mpr hA
  exact hf.congr (hOutside.mono hEq)

private lemma helperForLemma_7_11_openBox_isOpen
    {m : ℕ} (a b : Fin m → ℝ) :
    IsOpen ({x : EuclideanSpace ℝ (Fin m) |
      ∀ i : Fin m, a i < x i ∧ x i < b i}) := by
  let T : Fin m → Set (EuclideanSpace ℝ (Fin m)) :=
    fun i => {x : EuclideanSpace ℝ (Fin m) | a i < x i ∧ x i < b i}
  have hEq : {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i < x i ∧ x i < b i} =
      ⋂ i ∈ (Finset.univ : Finset (Fin m)), T i := by
    ext x
    simp [T]
  rw [hEq]
  refine isOpen_biInter_finset ?_
  intro i hi
  have hleft : IsOpen {x : EuclideanSpace ℝ (Fin m) | a i < (EuclideanSpace.proj i) x} := by
    exact isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  have hright : IsOpen {x : EuclideanSpace ℝ (Fin m) | (EuclideanSpace.proj i) x < b i} := by
    exact isOpen_lt (EuclideanSpace.proj i).continuous continuous_const
  simpa [T, Set.ofPred_and, EuclideanSpace.proj] using hleft.inter hright

private lemma helperForLemma_7_11_preimageImage_subset
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (V : Set (EuclideanSpace ℝ (Fin m))) :
    Subtype.val '' (f ⁻¹' V) ⊆ Ω := by
  rintro x ⟨xΩ, -, rfl⟩
  exact xΩ.2

private lemma helperForLemma_7_11_preimageImage_compl
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (V : Set (EuclideanSpace ℝ (Fin m))) :
    Subtype.val '' (f ⁻¹' Vᶜ) = Ω \ (Subtype.val '' (f ⁻¹' V)) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨xΩ, hxVcompl, rfl⟩
    constructor
    · exact xΩ.2
    · intro hxV
      rcases hxV with ⟨y, hyV, hyx⟩
      have hyEq : y = xΩ := Subtype.ext hyx
      exact hxVcompl (hyEq ▸ hyV)
  · intro hx
    rcases hx with ⟨hxΩ, hxnot⟩
    refine ⟨⟨x, hxΩ⟩, ?_, rfl⟩
    intro hxV
    apply hxnot
    exact ⟨⟨x, hxΩ⟩, hxV, rfl⟩

private lemma helperForLemma_7_11_preimageImage_iUnion
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (V : ℕ → Set (EuclideanSpace ℝ (Fin m))) :
    Subtype.val '' (f ⁻¹' (⋃ i, V i)) = ⋃ i, (Subtype.val '' (f ⁻¹' V i)) := by
  ext x
  constructor
  · intro hx
    rcases hx with ⟨xΩ, hxV, rfl⟩
    rcases Set.mem_iUnion.mp hxV with ⟨i, hxi⟩
    exact Set.mem_iUnion.mpr ⟨i, ⟨xΩ, hxi, rfl⟩⟩
  · intro hx
    rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
    rcases hxi with ⟨xΩ, hxVi, rfl⟩
    exact ⟨xΩ, Set.mem_iUnion.mpr ⟨i, hxVi⟩, rfl⟩

private def helperForLemma_7_11_openBoxFamily (m : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin m))) :=
  {B : Set (EuclideanSpace ℝ (Fin m)) |
    ∃ a b : Fin m → ℝ, B = {x : EuclideanSpace ℝ (Fin m) |
      ∀ i : Fin m, a i < x i ∧ x i < b i}}

private def helperForLemma_7_11_cylinderOpenFamily (m : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin m))) :=
  {S : Set (EuclideanSpace ℝ (Fin m)) |
    ∃ U : Fin m → Set ℝ, ∃ F : Finset (Fin m),
      (∀ i, i ∈ F → IsOpen (U i)) ∧
        S = {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, i ∈ F → x i ∈ U i}}

private lemma helperForLemma_7_11_cylinderOpen_isTopologicalBasis
    {m : ℕ} :
    TopologicalSpace.IsTopologicalBasis (helperForLemma_7_11_cylinderOpenFamily m) := by
  classical
  let CylFun : Set (Set (Fin m → ℝ)) :=
    {S : Set (Fin m → ℝ) |
      ∃ U : Fin m → Set ℝ, ∃ F : Finset (Fin m),
        (∀ i, i ∈ F → IsOpen (U i)) ∧ S = (F : Set (Fin m)).pi U}
  have hCylFunBasis : TopologicalSpace.IsTopologicalBasis CylFun := by
    simpa [CylFun] using
      (isTopologicalBasis_pi
        (fun _ : Fin m =>
          (TopologicalSpace.isTopologicalBasis_opens :
            TopologicalSpace.IsTopologicalBasis {U : Set ℝ | IsOpen U})))
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro W hW
    rcases hW with ⟨U, F, hU, rfl⟩
    have hEq :
        {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, i ∈ F → x i ∈ U i} =
          ⋂ i ∈ F, {x : EuclideanSpace ℝ (Fin m) | x i ∈ U i} := by
      ext x
      simp
    rw [hEq]
    refine isOpen_biInter_finset ?_
    intro i hi
    exact (hU i hi).preimage (EuclideanSpace.proj i).continuous
  · intro x V hx hV
    let e : EuclideanSpace ℝ (Fin m) ≃ₜ (Fin m → ℝ) :=
      (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
    have hxImage : e x ∈ e '' V := ⟨x, hx, rfl⟩
    have hImageOpen : IsOpen (e '' V) := e.isOpenMap V hV
    rcases hCylFunBasis.exists_subset_of_mem_open hxImage hImageOpen with
      ⟨Sfun, hSfun, hxSfun, hSfunSub⟩
    rcases hSfun with ⟨U, F, hU, rfl⟩
    refine ⟨{y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, i ∈ F → y i ∈ U i}, ?_, ?_, ?_⟩
    · exact ⟨U, F, hU, rfl⟩
    · intro i hi
      have hxCoord : (e x) i ∈ U i := hxSfun i hi
      simpa [e, EuclideanSpace.equiv] using hxCoord
    · intro y hy
      have hyImage : e y ∈ e '' V := by
        apply hSfunSub
        intro i hi
        have hyCoord : y i ∈ U i := hy i hi
        simpa [e, EuclideanSpace.equiv] using hyCoord
      rcases hyImage with ⟨z, hzV, hzEq⟩
      have hzy : z = y := e.injective hzEq
      exact hzy ▸ hzV

private lemma helperForLemma_7_11_openBox_refines_cylinder
    {m : ℕ} {S : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)}
    (hS : S ∈ helperForLemma_7_11_cylinderOpenFamily m) (hx : x ∈ S) :
    ∃ a b : Fin m → ℝ,
      x ∈ {y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i < y i ∧ y i < b i} ∧
      {y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i < y i ∧ y i < b i} ⊆ S := by
  classical
  rcases hS with ⟨U, F, hUOpen, rfl⟩
  have hxF : ∀ i, i ∈ F → x i ∈ U i := by
    intro i hi
    exact hx i hi
  have hInterval :
      ∀ i, i ∈ F → ∃ l u : ℝ, x i ∈ Set.Ioo l u ∧ Set.Ioo l u ⊆ U i := by
    intro i hi
    have hNhds : U i ∈ nhds (x i) := (hUOpen i hi).mem_nhds (hxF i hi)
    exact mem_nhds_iff_exists_Ioo_subset.mp hNhds
  let l : ∀ i : Fin m, i ∈ F → ℝ := fun i hi => Classical.choose (hInterval i hi)
  let u : ∀ i : Fin m, i ∈ F → ℝ := fun i hi =>
    Classical.choose (Classical.choose_spec (hInterval i hi))
  have hxIoo : ∀ i : Fin m, ∀ hi : i ∈ F, x i ∈ Set.Ioo (l i hi) (u i hi) := by
    intro i hi
    exact (Classical.choose_spec (Classical.choose_spec (hInterval i hi))).1
  have hIooSubset :
      ∀ i : Fin m, ∀ hi : i ∈ F, Set.Ioo (l i hi) (u i hi) ⊆ U i := by
    intro i hi
    exact (Classical.choose_spec (Classical.choose_spec (hInterval i hi))).2
  let a : Fin m → ℝ := fun i => if hi : i ∈ F then l i hi else x i - 1
  let b : Fin m → ℝ := fun i => if hi : i ∈ F then u i hi else x i + 1
  refine ⟨a, b, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ F
    · have hxi : x i ∈ Set.Ioo (l i hi) (u i hi) := hxIoo i hi
      simpa [a, b, hi, Set.mem_Ioo] using hxi
    · have hlt1 : x i - 1 < x i := by linarith
      have hlt2 : x i < x i + 1 := by linarith
      simpa [a, b, hi] using And.intro hlt1 hlt2
  · intro y hy
    intro i hi
    have hyi : y i ∈ Set.Ioo (a i) (b i) := hy i
    have hyi' : y i ∈ Set.Ioo (l i hi) (u i hi) := by
      simpa [a, b, hi, Set.mem_Ioo] using hyi
    exact hIooSubset i hi hyi'

private lemma helperForLemma_7_11_openBox_isTopologicalBasis
    {m : ℕ} :
    TopologicalSpace.IsTopologicalBasis (helperForLemma_7_11_openBoxFamily m) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro W hW
    rcases hW with ⟨a, b, rfl⟩
    exact helperForLemma_7_11_openBox_isOpen a b
  · intro x U hx hU
    have hCylBasis :
        TopologicalSpace.IsTopologicalBasis (helperForLemma_7_11_cylinderOpenFamily m) :=
      helperForLemma_7_11_cylinderOpen_isTopologicalBasis (m := m)
    rcases hCylBasis.exists_subset_of_mem_open hx hU with ⟨S, hS, hxS, hSU⟩
    rcases helperForLemma_7_11_openBox_refines_cylinder (m := m) hS hxS with
      ⟨a, b, hxBox, hBoxS⟩
    refine ⟨{y : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i < y i ∧ y i < b i}, ?_, hxBox, ?_⟩
    · exact ⟨a, b, rfl⟩
    · exact hBoxS.trans hSU

private lemma helperForLemma_7_11_isOpen_measurableSet_generateFrom_openBoxes
    {m : ℕ} {V : Set (EuclideanSpace ℝ (Fin m))}
    (hV : IsOpen V) :
    @MeasurableSet (EuclideanSpace ℝ (Fin m))
      (MeasurableSpace.generateFrom
        {B : Set (EuclideanSpace ℝ (Fin m)) |
          ∃ a b : Fin m → ℝ, B = {x : EuclideanSpace ℝ (Fin m) |
            ∀ i : Fin m, a i < x i ∧ x i < b i}}) V := by
  have hBasis :
      TopologicalSpace.IsTopologicalBasis (helperForLemma_7_11_openBoxFamily m) :=
    helperForLemma_7_11_openBox_isTopologicalBasis (m := m)
  have hBorel :
      borel (EuclideanSpace ℝ (Fin m)) =
        MeasurableSpace.generateFrom (helperForLemma_7_11_openBoxFamily m) :=
    hBasis.borel_eq_generateFrom
  have hVMeasBorel :
      @MeasurableSet (EuclideanSpace ℝ (Fin m))
        (borel (EuclideanSpace ℝ (Fin m))) V := by
    rw [← BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin m))]
    exact hV.measurableSet
  have hVMeas :
      @MeasurableSet (EuclideanSpace ℝ (Fin m))
        (MeasurableSpace.generateFrom (helperForLemma_7_11_openBoxFamily m)) V := by
    rw [← hBorel]
    exact hVMeasBorel
  change @MeasurableSet (EuclideanSpace ℝ (Fin m))
    (MeasurableSpace.generateFrom (helperForLemma_7_11_openBoxFamily m)) V
  exact hVMeas

private lemma helperForLemma_7_11_nullMeasurable_preimage_of_generateFrom
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)}
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    (hbox : ∀ a b : Fin m → ℝ,
      MeasureTheory.NullMeasurableSet
        (Subtype.val '' (f ⁻¹' {x : EuclideanSpace ℝ (Fin m) |
          ∀ i : Fin m, a i < x i ∧ x i < b i}))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) :
    ∀ V : Set (EuclideanSpace ℝ (Fin m)),
      @MeasurableSet (EuclideanSpace ℝ (Fin m))
        (MeasurableSpace.generateFrom
          {B : Set (EuclideanSpace ℝ (Fin m)) |
            ∃ a b : Fin m → ℝ, B = {x : EuclideanSpace ℝ (Fin m) |
              ∀ i : Fin m, a i < x i ∧ x i < b i}}) V →
        MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' V))
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  let C : Set (Set (EuclideanSpace ℝ (Fin m))) :=
    {B : Set (EuclideanSpace ℝ (Fin m)) |
      ∃ a b : Fin m → ℝ, B = {x : EuclideanSpace ℝ (Fin m) |
        ∀ i : Fin m, a i < x i ∧ x i < b i}}
  intro V hV
  have hInd :
      ∀ W : Set (EuclideanSpace ℝ (Fin m)),
        @MeasurableSet (EuclideanSpace ℝ (Fin m)) (MeasurableSpace.generateFrom C) W →
          MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' W))
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
    intro W hW
    refine MeasurableSpace.generateFrom_induction (C := C)
      (p := fun W _ =>
        MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' W))
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
      ?_ ?_ ?_ ?_ W hW
    · intro W hWC hWMeas
      rcases hWC with ⟨a, b, rfl⟩
      exact hbox a b
    · simpa using (MeasureTheory.nullMeasurableSet_empty :
        MeasureTheory.NullMeasurableSet (∅ : Set (EuclideanSpace ℝ (Fin n)))
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    · intro W hWMeas hWNull
      rw [helperForLemma_7_11_preimageImage_compl (f := f) W]
      exact hΩ.diff hWNull
    · intro W hWMeas hWNull
      rw [helperForLemma_7_11_preimageImage_iUnion (f := f) W]
      exact MeasureTheory.NullMeasurableSet.iUnion hWNull
  simpa [C] using hInd V hV

/-- A function on a null-measurable Euclidean subset satisfies the measurable-function predicate exactly when all strict coordinate open-box preimages are null-measurable in the ambient space. -/
theorem isLebesgueMeasurableFunction_iff_preimage_openBox_nullMeasurable
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : Ω → EuclideanSpace ℝ (Fin m)} :
    MeasureTheory.NullMeasurableSet Ω
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) →
      (IsLebesgueMeasurableFunction n m Ω f ↔
        ∀ a b : Fin m → ℝ,
          MeasureTheory.NullMeasurableSet
            (Subtype.val '' (f ⁻¹' {x : EuclideanSpace ℝ (Fin m) |
              ∀ i : Fin m, a i < x i ∧ x i < b i}))
            (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n)))) := by
  intro hΩ
  constructor
  · intro hf a b
    rcases hf with ⟨hΩf, hOpenPreimage⟩
    have hOpenBox :
        IsOpen ({x : EuclideanSpace ℝ (Fin m) |
          ∀ i : Fin m, a i < x i ∧ x i < b i}) :=
      helperForLemma_7_11_openBox_isOpen a b
    rcases hOpenPreimage
        ({x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i < x i ∧ x i < b i})
        hOpenBox with ⟨E, hE, hEq⟩
    have hInter :
        MeasureTheory.NullMeasurableSet (Ω ∩ E)
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) :=
      hΩf.inter hE
    exact hEq.symm ▸ hInter
  · intro hbox
    refine ⟨hΩ, ?_⟩
    intro V hV
    let C : Set (Set (EuclideanSpace ℝ (Fin m))) :=
      {B : Set (EuclideanSpace ℝ (Fin m)) |
        ∃ a b : Fin m → ℝ, B = {x : EuclideanSpace ℝ (Fin m) |
          ∀ i : Fin m, a i < x i ∧ x i < b i}}
    have hVMeas : @MeasurableSet (EuclideanSpace ℝ (Fin m)) (MeasurableSpace.generateFrom C) V := by
      simpa [C] using
        (helperForLemma_7_11_isOpen_measurableSet_generateFrom_openBoxes (m := m) hV)
    have hPreNull :
        MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' V))
          (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
      exact helperForLemma_7_11_nullMeasurable_preimage_of_generateFrom hΩ hbox V hVMeas
    refine ⟨Subtype.val '' (f ⁻¹' V), hPreNull, ?_⟩
    have hSubset : Subtype.val '' (f ⁻¹' V) ⊆ Ω :=
      helperForLemma_7_11_preimageImage_subset (f := f) V
    ext x
    constructor
    · intro hx
      exact ⟨hSubset hx, hx⟩
    · intro hx
      exact hx.2


end
