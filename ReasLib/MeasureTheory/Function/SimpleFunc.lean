/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Countable.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Simple functions and indicator expansions

A measurable function with finite range defines a simple function by
taking its singleton fibers. For an additive codomain, this yields a
finite sum of constants times indicators of disjoint measurable sets.
For extended nonnegative values, the lower integral is the corresponding
sum of constants weighted by the measures of the sets.

A measurable extended nonnegative function is the supremum of its
increasing simple approximations. Expanding the increments of those
approximations gives a countable sum of weighted measurable indicators.
-/

public section

open scoped BigOperators

namespace MeasureTheory

variable {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSingletonClass β]

/-- A measurable map with finite range into a space with measurable singletons defines a
canonical simple function, with fibers given by preimages of singletons. -/
@[expose] def SimpleFunc.ofMeasurable {f : Ω → β} (hf : Measurable f)
    (hfin : (Set.range f).Finite) : SimpleFunc Ω β :=
  ⟨f, fun y ↦ MeasurableSet.preimage (measurableSet_singleton y) hf, hfin⟩

/-- The simple function associated to a measurable finite-range map into a space with
measurable singletons has the original map as its underlying function. -/
@[simp] theorem SimpleFunc.coe_ofMeasurable {f : Ω → β} (hf : Measurable f)
    (hfin : (Set.range f).Finite) :
    ((SimpleFunc.ofMeasurable hf hfin : SimpleFunc Ω β) : Ω → β) = f :=
  SimpleFunc.coe_mk f (fun y ↦ MeasurableSet.preimage (measurableSet_singleton y) hf) hfin

/-- A map into a measurable space with measurable singletons is the underlying function of a
simple function exactly when it is measurable and has finite range. -/
theorem SimpleFunc.exists_coe_eq_iff {f : Ω → β} :
    (∃ sf : SimpleFunc Ω β, (sf : Ω → β) = f) ↔ Measurable f ∧ (Set.range f).Finite := by
  constructor
  · rintro ⟨sf, rfl⟩
    exact ⟨sf.measurable, sf.finite_range⟩
  · rintro ⟨hf, hfin⟩
    exact ⟨SimpleFunc.ofMeasurable hf hfin, SimpleFunc.coe_ofMeasurable hf hfin⟩

/-- A map into an additive commutative monoid with measurable singletons is measurable with
finite range exactly when it is a finite sum of constants times indicators of pairwise disjoint
measurable sets. The forward representation uses the fibers over the range of the map. -/
theorem measurable_finite_range_iff_exists_disjoint_indicator_sum [AddCommMonoid β]
    {f : Ω → β} :
    Measurable f ∧ (Set.range f).Finite ↔
      ∃ n : ℕ, ∃ A : Fin n → Set Ω, ∃ α : Fin n → β,
        (∀ i, MeasurableSet (A i)) ∧
        Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        ∀ x, f x = ∑ i, (A i).indicator (fun _ ↦ α i) x := by
  classical
  constructor
  · intro hf
    obtain ⟨sf, rfl⟩ := SimpleFunc.exists_coe_eq_iff.mpr hf
    let e := sf.range.equivFin
    let α (i : Fin sf.range.card) : β := (e.symm i).val
    let A (i : Fin sf.range.card) : Set Ω := sf ⁻¹' {α i}
    have hα : Function.Injective α := fun _ _ h ↦ e.symm.injective (Subtype.ext h)
    refine ⟨sf.range.card, A, α, fun i ↦ sf.measurableSet_fiber (α i), ?_, ?_⟩
    · intro i j hij
      refine Set.disjoint_left.mpr (fun x hxi hxj ↦ ?_)
      have hi : sf x = α i := hxi
      have hj : sf x = α j := hxj
      exact hij (hα (hi.symm.trans hj))
    · intro x
      let i := e ⟨sf x, sf.mem_range_self x⟩
      have hi : sf x = α i := by simp [α, i]
      have hxi : x ∈ A i := hi
      calc
        sf x = (A i).indicator (fun _ ↦ α i) x := by
          rw [Set.indicator_of_mem hxi]
          exact hi
        _ = ∑ j, (A j).indicator (fun _ ↦ α j) x := by
          symm
          refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (by simp)
          apply Set.indicator_of_notMem
          intro hxj
          have hj : sf x = α j := hxj
          exact hji (hα (hj.symm.trans hi))
  · rintro ⟨n, A, α, hA, _, hsum⟩
    let g (i : Fin n) : SimpleFunc Ω β := (SimpleFunc.const Ω (α i)).restrict (A i)
    apply SimpleFunc.exists_coe_eq_iff.mp
    refine ⟨∑ i, g i, funext (fun x ↦ ?_)⟩
    let eval : SimpleFunc Ω β →+ β :=
      { toFun := fun s ↦ s x
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    calc
      (∑ i, g i : SimpleFunc Ω β) x = ∑ i, g i x := map_sum eval g Finset.univ
      _ = ∑ i, (A i).indicator (fun _ ↦ α i) x := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        exact (SimpleFunc.const Ω (α i)).restrict_apply (hA i) x
      _ = f x := (hsum x).symm

/-- A map into an additive commutative monoid with measurable singletons has a simple-function
representative exactly when it is a finite sum of constants times indicators of pairwise disjoint
measurable sets. -/
theorem SimpleFunc.exists_coe_eq_iff_exists_disjoint_indicator_sum [AddCommMonoid β]
    {f : Ω → β} :
    (∃ sf : SimpleFunc Ω β, (sf : Ω → β) = f) ↔
      ∃ n : ℕ, ∃ A : Fin n → Set Ω, ∃ α : Fin n → β,
        (∀ i, MeasurableSet (A i)) ∧
        Pairwise (fun i j ↦ Disjoint (A i) (A j)) ∧
        ∀ x, f x = ∑ i, (A i).indicator (fun _ ↦ α i) x := by
  rw [SimpleFunc.exists_coe_eq_iff, measurable_finite_range_iff_exists_disjoint_indicator_sum]

section

open scoped ENNReal

/-- The lower integral of a finite sum of nonnegative constants restricted to measurable sets
is the sum of the measures of those sets weighted by the corresponding constants. -/
theorem SimpleFunc.lintegral_sum_restrict_const
    (μ : Measure Ω) {ι : Type*} (s : Finset ι) (A : ι → Set Ω) (α : ι → ℝ≥0∞)
    (hA : ∀ i, MeasurableSet (A i)) :
    (∑ i ∈ s, (SimpleFunc.const Ω (α i)).restrict (A i)).lintegral μ =
      ∑ i ∈ s, α i * μ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, SimpleFunc.zero_lintegral]
  | insert i s hi hs =>
      -- Use additivity and evaluate the newly inserted restricted constant.
      simp only [Finset.sum_insert hi, SimpleFunc.add_lintegral,
        SimpleFunc.restrict_const_lintegral (α i) (hA i), hs]

/-- The lower integral of an extended nonnegative simple function represented by a finite
sum of constants times indicators of pairwise disjoint measurable sets is the sum of the
set measures weighted by the corresponding constants. -/
theorem SimpleFunc.lintegral_eq_sum_mul_measure_of_indicator
    (μ : Measure Ω) (f : SimpleFunc Ω ENNReal)
    {n : ℕ} (A : Fin n → Set Ω) (α : Fin n → ENNReal)
    (hA_meas : ∀ i, MeasurableSet (A i))
    (_hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hfA : (f : Ω → ENNReal) = fun ω ↦ ∑ i, (A i).indicator (fun _ ↦ α i) ω) :
    f.lintegral μ = ∑ i, α i * μ (A i) := by
  classical
  let g (i : Fin n) : SimpleFunc Ω ENNReal := (SimpleFunc.const Ω (α i)).restrict (A i)
  -- Express the normal representation as a sum of restricted constants and use additivity
  -- and the lower integral formula for each restricted constant.
  have hfg : f = ∑ i, g i := by
    ext ω
    let eval : SimpleFunc Ω ENNReal →+ ENNReal :=
      { toFun := fun s ↦ s ω
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    calc
      f ω = ∑ i, (A i).indicator (fun _ ↦ α i) ω :=
        congrArg (fun h : Ω → ENNReal ↦ h ω) hfA
      _ = ∑ i, g i ω := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        exact ((SimpleFunc.const Ω (α i)).restrict_apply (hA_meas i) ω).symm
      _ = (∑ i, g i : SimpleFunc Ω ENNReal) ω := (map_sum eval g Finset.univ).symm
  rw [hfg]
  exact SimpleFunc.lintegral_sum_restrict_const μ Finset.univ A α hA_meas

/-- Two finite representations of the same extended nonnegative simple function by constants
times indicators of pairwise disjoint measurable sets give the same weighted sum of set
measures. -/
theorem SimpleFunc.sum_mul_measure_eq_of_indicator
    (μ : Measure Ω) (f : SimpleFunc Ω ENNReal)
    {m n : ℕ} (A : Fin m → Set Ω) (B : Fin n → Set Ω)
    (α : Fin m → ENNReal) (β : Fin n → ENNReal)
    (hA_meas : ∀ i, MeasurableSet (A i))
    (hB_meas : ∀ j, MeasurableSet (B j))
    (hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hB_disj : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hfA : (f : Ω → ENNReal) = fun ω ↦ ∑ i, (A i).indicator (fun _ ↦ α i) ω)
    (hfB : (f : Ω → ENNReal) = fun ω ↦ ∑ j, (B j).indicator (fun _ ↦ β j) ω) :
    ∑ i, α i * μ (A i) = ∑ j, β j * μ (B j) := by
  rw [← SimpleFunc.lintegral_eq_sum_mul_measure_of_indicator μ f A α hA_meas hA_disj hfA,
    SimpleFunc.lintegral_eq_sum_mul_measure_of_indicator μ f B β hB_meas hB_disj hfB]

variable {f : Ω → ℝ≥0∞}

/-- A measurable extended nonnegative function is the pointwise supremum of an increasing
sequence of nonnegative simple functions. -/
theorem exists_monotone_simpleFunc_iSup_eq_of_measurable (hf : Measurable f) :
    ∃ fs : ℕ → SimpleFunc Ω ℝ≥0∞, Monotone fs ∧ (⨆ n, ⇑(fs n)) = f := by
  -- Use the canonical monotone approximation of an `ℝ≥0∞`-valued measurable function.
  refine ⟨SimpleFunc.eapprox f, SimpleFunc.monotone_eapprox f, ?_⟩
  -- Mathlib identifies the pointwise supremum of these approximants with `f`.
  exact SimpleFunc.iSup_coe_eapprox hf

/-- A nonnegative simple function, coerced to extended nonnegative values, is the finite sum
of its values times the indicators of the corresponding singleton fibers. -/
theorem SimpleFunc.coe_nnreal_eq_sum_indicator_fiber (s : SimpleFunc Ω NNReal) :
    (fun ω ↦ (s ω : ℝ≥0∞)) =
      fun ω ↦ ∑ r ∈ s.range, ((s ⁻¹' ({r} : Set NNReal)).indicator (fun _ ↦ (r : ℝ≥0∞)) ω) := by
  classical
  -- At each point, exactly the fiber corresponding to the value `s ω` contributes.
  funext ω
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  rw [Finset.sum_eq_single_of_mem (s ω) (s.mem_range_self ω)]
  · simp
  · intro b hb hbs
    by_cases h : s ω = b
    · exact False.elim (hbs h.symm)
    · simp [h]

/-- A measurable extended nonnegative function equals the sum over the singleton fibers of
its simple approximation increments, each weighted by its increment value. -/
theorem SimpleFunc.eq_tsum_indicator_eapproxDiff (hf : Measurable f) :
    f = fun ω ↦
      ∑' i : Σ n, {r // r ∈ (SimpleFunc.eapproxDiff f n).range},
        (((SimpleFunc.eapproxDiff f i.1) ⁻¹' ({i.2.1} : Set NNReal)).indicator
          (fun _ ↦ (i.2.1 : ℝ≥0∞)) ω) := by
  -- Rewrite the increment series as a sigma-sum, then expand each simple increment by its range.
  funext ω
  calc
    f ω = ∑' n, ((SimpleFunc.eapproxDiff f n ω : NNReal) : ℝ≥0∞) := by
      symm
      exact SimpleFunc.tsum_eapproxDiff f hf ω
    _ = ∑' n, ∑ r ∈ (SimpleFunc.eapproxDiff f n).range,
          (((SimpleFunc.eapproxDiff f n) ⁻¹' ({r} : Set NNReal)).indicator
            (fun _ ↦ (r : ℝ≥0∞)) ω) := by
      refine tsum_congr fun n => ?_
      -- Decompose the `n`-th simple increment into its singleton fibers.
      simpa using congrArg (fun g : Ω → ℝ≥0∞ => g ω)
        (SimpleFunc.coe_nnreal_eq_sum_indicator_fiber (s := SimpleFunc.eapproxDiff f n))
    _ = ∑' n, ∑' r : {r // r ∈ (SimpleFunc.eapproxDiff f n).range},
          (((SimpleFunc.eapproxDiff f n) ⁻¹' ({r.1} : Set NNReal)).indicator
            (fun _ ↦ (r.1 : ℝ≥0∞)) ω) := by
      refine tsum_congr fun n => ?_
      -- Convert the finite range sum into a `tsum` over the finite subtype.
      exact (Finset.tsum_subtype ((SimpleFunc.eapproxDiff f n).range)
        (fun r : NNReal ↦
          (((SimpleFunc.eapproxDiff f n) ⁻¹' ({r} : Set NNReal)).indicator
            (fun _ ↦ (r : ℝ≥0∞)) ω))).symm
    _ = ∑' i : Σ n, {r // r ∈ (SimpleFunc.eapproxDiff f n).range},
          (((SimpleFunc.eapproxDiff f i.1) ⁻¹' ({i.2.1} : Set NNReal)).indicator
            (fun _ ↦ (i.2.1 : ℝ≥0∞)) ω) := by
      -- Collapse the iterated series into a single sigma-indexed series.
      symm
      simpa using
        (ENNReal.tsum_sigma' (fun i : Σ n, {r // r ∈ (SimpleFunc.eapproxDiff f n).range} ↦
          (((SimpleFunc.eapproxDiff f i.1) ⁻¹' ({i.2.1} : Set NNReal)).indicator
            (fun _ ↦ (i.2.1 : ℝ≥0∞)) ω)))

/-- The indicator series over the singleton fibers of the simple approximation increments
can be indexed by natural numbers, with every resulting set measurable. -/
private theorem exists_nat_indicator_tsum_eq_eapproxDiff :
    ∃ (A : ℕ → Set Ω) (α : ℕ → ℝ≥0∞), (∀ n, MeasurableSet (A n)) ∧
      (fun ω ↦
        ∑' i : Σ n, {r // r ∈ (SimpleFunc.eapproxDiff f n).range},
          (((SimpleFunc.eapproxDiff f i.1) ⁻¹' ({i.2.1} : Set NNReal)).indicator
            (fun _ ↦ (i.2.1 : ℝ≥0∞)) ω))
        = fun ω ↦ ∑' n, (A n).indicator (fun _ ↦ α n) ω := by
  classical
  let ι := Σ n, {r // r ∈ (SimpleFunc.eapproxDiff f n).range}
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let fiber (i : ι) : Set Ω := (SimpleFunc.eapproxDiff f i.1) ⁻¹' {i.2.1}
  let coeff (i : ι) : ℝ≥0∞ := i.2.1
  let family : ℕ → Set Ω × ℝ≥0∞ :=
    Function.extend e (fun i ↦ (fiber i, coeff i)) (fun _ ↦ (∅, 0))
  have onRange (i : ι) : family (e i) = (fiber i, coeff i) :=
    he.extend_apply _ _ i
  have offRange (n : ℕ) (hn : n ∉ Set.range e) : family n = (∅, 0) :=
    Function.extend_apply' _ _ n hn
  refine ⟨fun n ↦ (family n).1, fun n ↦ (family n).2, ?_, ?_⟩
  · intro n
    change MeasurableSet (family n).1
    by_cases hn : n ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hn
      rw [onRange i]
      exact (SimpleFunc.eapproxDiff f i.1).measurableSet_fiber i.2.1
    · rw [offRange n hn]
      exact MeasurableSet.empty
  · funext ω
    let term (i : ι) : ℝ≥0∞ := (fiber i).indicator (fun _ ↦ coeff i) ω
    have padded (n : ℕ) :
        (family n).1.indicator (fun _ ↦ (family n).2) ω =
          Function.extend e term 0 n := by
      by_cases hn : n ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hn
        rw [onRange i, he.extend_apply term (0 : ℕ → ℝ≥0∞) i]
      · rw [offRange n hn, Function.extend_apply' term (0 : ℕ → ℝ≥0∞) n hn]
        simp
    change (∑' i, term i) = ∑' n, (family n).1.indicator (fun _ ↦ (family n).2) ω
    simp_rw [padded]
    exact (tsum_extend_zero he term).symm

/-- A measurable extended nonnegative function can be written as a countable sum of
nonnegative constants times indicators of measurable sets. -/
theorem exists_indicator_tsum_eq_of_measurable (hf : Measurable f) :
    ∃ (A : ℕ → Set Ω) (α : ℕ → ℝ≥0∞), (∀ n, MeasurableSet (A n)) ∧
      f = fun ω ↦ ∑' n, (A n).indicator (fun _ ↦ α n) ω := by
  rcases exists_nat_indicator_tsum_eq_eapproxDiff (f := f) with ⟨A, α, hA, hreindex⟩
  refine ⟨A, α, hA, ?_⟩
  -- First identify `f` with the sigma-indexed indicator expansion, then reindex by `ℕ`.
  calc
    f = fun ω ↦
      ∑' i : Σ n, {r // r ∈ (SimpleFunc.eapproxDiff f n).range},
        (((SimpleFunc.eapproxDiff f i.1) ⁻¹' ({i.2.1} : Set NNReal)).indicator
          (fun _ ↦ (i.2.1 : ℝ≥0∞)) ω) := SimpleFunc.eq_tsum_indicator_eapproxDiff (f := f) hf
    _ = fun ω ↦ ∑' n, (A n).indicator (fun _ ↦ α n) ω := hreindex

end

end MeasureTheory
