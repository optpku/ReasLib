module

/-
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

public import ReasLib.Probability.Independence.Conditional
public import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory

namespace ProbabilityTheory
namespace BernoulliPair

/-- The uniform probability law on all four pairs in `Fin 2 × Fin 2`. -/
noncomputable abbrev uniformMeasure : Measure (Fin 2 × Fin 2) :=
  uniformOn Set.univ

/-- The first Bernoulli coordinate on `Fin 2 × Fin 2`, viewed as an
`ℝ`-valued random variable. -/
@[expose] def first : Fin 2 × Fin 2 → ℝ :=
  fun ω ↦ ω.1

/-- The second Bernoulli coordinate on `Fin 2 × Fin 2`, viewed as an
`ℝ`-valued random variable. -/
@[expose] def second : Fin 2 × Fin 2 → ℝ :=
  fun ω ↦ ω.2

/-- The first Bernoulli coordinate is measurable. -/
theorem measurable_first : Measurable first := by
  -- Proof comment: the domain is a finite discrete space, so every function is measurable.
  simpa [first] using
    (Measurable.of_discrete : Measurable first)

/-- The second Bernoulli coordinate is measurable. -/
theorem measurable_second : Measurable second := by
  -- Proof comment: the second coordinate is also a function on a discrete finite space.
  simpa [second] using
    (Measurable.of_discrete : Measurable second)

/-- The intermediate conditioning `σ`-algebra `σ(X + Y)` on the
Bernoulli product space. -/
abbrev sumConditioning : MeasurableSpace (Fin 2 × Fin 2) :=
  MeasurableSpace.comap (first + second) inferInstance

/-- The larger conditioning `σ`-algebra `σ(X, Y)` on the Bernoulli
product space. -/
abbrev pairConditioning : MeasurableSpace (Fin 2 × Fin 2) :=
  MeasurableSpace.comap
    (fun ω ↦ (first ω, second ω)) inferInstance

/-- Every singleton of `Fin 2 × Fin 2` is measurable for `σ(X, Y)`. -/
private theorem measurableSet_singleton_pairConditioning (ω : Fin 2 × Fin 2) :
    MeasurableSet[pairConditioning] ({ω} : Set (Fin 2 × Fin 2)) := by
  refine ⟨
    {(first ω, second ω)},
    measurableSet_singleton _,
    ?_
  ⟩
  ext x
  constructor
  · intro hx
    rcases ω with ⟨i, j⟩
    rcases x with ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [first, second] at hx ⊢
  · intro hx
    rcases ω with ⟨i, j⟩
    rcases x with ⟨i', j'⟩
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      simp [first, second] at hx ⊢

/-- The real-valued pair of Bernoulli coordinates is injective and generates the ambient
measurable space on `Fin 2 × Fin 2`. -/
theorem pairConditioning_eq :
    pairConditioning =
      (inferInstance : MeasurableSpace (Fin 2 × Fin 2)) := by
  refine le_antisymm ?_ ?_
  · -- The pair is measurable for the ambient discrete measurable space.
    have hPair :
        Measurable (fun ω : Fin 2 × Fin 2 ↦
          (first ω, second ω)) := by
      fun_prop
    simpa [pairConditioning] using hPair.comap_le
  · intro s hs
    exact @Set.Finite.measurableSet _ pairConditioning
      (@MeasurableSingletonClass.mk _ pairConditioning
        measurableSet_singleton_pairConditioning) s (Set.toFinite s)

/-- Transporting the uniform law from the pair-generated `σ`-algebra to the ambient
measurable space gives the ambient uniform law. -/
private theorem uniformMeasure_pairConditioning_eq :
    cast (congrArg (@Measure (Fin 2 × Fin 2)) pairConditioning_eq)
      (@uniformOn _ pairConditioning Set.univ) = uniformMeasure := by
  have transport (m : MeasurableSpace (Fin 2 × Fin 2)) (h : pairConditioning = m) :
      cast (congrArg (@Measure (Fin 2 × Fin 2)) h)
        (@uniformOn _ pairConditioning Set.univ) = @uniformOn _ m Set.univ := by
    subst m
    rfl
  exact transport _ pairConditioning_eq

/-- `σ(X + Y)` is a sub-`σ`-algebra of `σ(X, Y)`. -/
theorem sumConditioning_le_pairConditioning :
    sumConditioning ≤ pairConditioning := by
  -- Proof comment: `X + Y` is a measurable function of the pair `(X, Y)`.
  have hpair :
      Measurable[pairConditioning]
        (fun ω ↦ (first ω, second ω)) :=
    Measurable.of_comap_le le_rfl
  exact ((measurable_fst.add measurable_snd).comp hpair).comap_le

/-- `σ(X + Y)` is a sub-`σ`-algebra of the ambient measurable space. -/
theorem sumConditioning_le :
    sumConditioning ≤
      (inferInstance : MeasurableSpace (Fin 2 × Fin 2)) := by
  -- Proof comment: the sum map is measurable in the ambient discrete measurable space.
  simpa [sumConditioning] using
    ((measurable_first.add measurable_second).comap_le)

/-- `σ(X, Y)` is a sub-`σ`-algebra of the ambient measurable space. -/
theorem pairConditioning_le :
    pairConditioning ≤
      (inferInstance : MeasurableSpace (Fin 2 × Fin 2)) := by
  -- Proof comment: the pair map is measurable because both coordinate projections are measurable.
  have hPair :
      Measurable (fun ω : Fin 2 × Fin 2 ↦
        (first ω, second ω)) := by
    fun_prop
  simpa [pairConditioning] using
    hPair.comap_le

/-- The coordinate-generated `σ`-algebras, with `false` indexing the first coordinate and
`true` indexing the second. -/
abbrev coordinateSubalgebras : Bool → MeasurableSpace (Fin 2 × Fin 2)
  | false => MeasurableSpace.comap first inferInstance
  | true => MeasurableSpace.comap second inferInstance

/-- Under `uniformMeasure`, rectangle events for the two coordinates factor. -/
private theorem measure_preimage_inter (s t : Set ℝ) :
    uniformMeasure (first ⁻¹' s ∩ second ⁻¹' t) =
      uniformMeasure (first ⁻¹' s) * uniformMeasure (second ⁻¹' t) := by
  classical
  let xs : Finset (Fin 2) := Finset.univ.filter fun i ↦ (i : ℝ) ∈ s
  let ys : Finset (Fin 2) := Finset.univ.filter fun j ↦ (j : ℝ) ∈ t
  let xySet : Set (Fin 2 × Fin 2) :=
    ((xs.product ys : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2))
  let xSet : Set (Fin 2 × Fin 2) :=
    ((xs.product (Finset.univ : Finset (Fin 2)) : Finset (Fin 2 × Fin 2)) :
      Set (Fin 2 × Fin 2))
  let ySet : Set (Fin 2 × Fin 2) :=
    (((Finset.univ : Finset (Fin 2)).product ys : Finset (Fin 2 × Fin 2)) :
      Set (Fin 2 × Fin 2))
  have hInter :
      first ⁻¹' s ∩ second ⁻¹' t =
        xySet := by
    ext ω
    simp [xySet, xs, ys, first, second]
  have hFirst :
      first ⁻¹' s =
        xSet := by
    ext ω
    simp [xSet, xs, first]
  have hSecond :
      second ⁻¹' t =
        ySet := by
    ext ω
    simp [ySet, ys, second]
  rw [hInter, hFirst, hSecond]
  change
    ((uniformMeasure : Measure (Fin 2 × Fin 2)) xySet) =
      ((uniformMeasure : Measure (Fin 2 × Fin 2)) xSet) * ((uniformMeasure : Measure (Fin 2 × Fin 2)) ySet)
  have hLeft :
      ((uniformMeasure : Measure (Fin 2 × Fin 2)) xySet) =
        (xs.card * ys.card : ENNReal) / (4 : ENNReal) := by
    change ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 × Fin 2)) xySet =
      (xs.card * ys.card : ENNReal) / (4 : ENNReal)
    simpa [xySet, Finset.card_product] using
      (ProbabilityTheory.uniformOn_apply_finset'
        (Finset.univ.measurableSet) (xs.product ys).measurableSet)
  have hLeftFirst :
      ((uniformMeasure : Measure (Fin 2 × Fin 2)) xSet) =
        (xs.card * 2 : ENNReal) / (4 : ENNReal) := by
    change ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 × Fin 2)) xSet =
      (xs.card * 2 : ENNReal) / (4 : ENNReal)
    simpa [xSet, Finset.card_product] using
      (ProbabilityTheory.uniformOn_apply_finset'
        (Finset.univ.measurableSet) (xs.product (Finset.univ : Finset (Fin 2))).measurableSet)
  have hLeftSecond :
      ((uniformMeasure : Measure (Fin 2 × Fin 2)) ySet) =
        (2 * ys.card : ENNReal) / (4 : ENNReal) := by
    change ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2 × Fin 2)) ySet =
      (2 * ys.card : ENNReal) / (4 : ENNReal)
    simpa [ySet, Finset.card_product] using
      (ProbabilityTheory.uniformOn_apply_finset'
        (Finset.univ.measurableSet) ((Finset.univ : Finset (Fin 2)).product ys).measurableSet)
  rw [hLeft, hLeftFirst, hLeftSecond]
  have hxs : xs.card ≤ 2 := by
    simpa [xs] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin 2)) fun i ↦ (i : ℝ) ∈ s)
  have hys : ys.card ≤ 2 := by
    simpa [ys] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin 2)) fun j ↦ (j : ℝ) ∈ t)
  have hxs_cases : xs.card = 0 ∨ xs.card = 1 ∨ xs.card = 2 := by
    omega
  have hys_cases : ys.card = 0 ∨ ys.card = 1 ∨ ys.card = 2 := by
    omega
  rcases hxs_cases with hxs0 | hxs1 | hxs2
  · rw [hxs0]
    rcases hys_cases with hys0 | hys1 | hys2
    · rw [hys0]
      norm_num [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    · rw [hys1]
      norm_num [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    · rw [hys2]
      norm_num [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  · rw [hxs1]
    rcases hys_cases with hys0 | hys1 | hys2
    · rw [hys0]
      norm_num [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    · rw [hys1]
      have hx : (((1 : ENNReal) * 1) / 4) ≠ ⊤ := by
        exact
          (by
            finiteness :
              (((1 : ENNReal) * 1) / 4) < ⊤).ne
      have hy :
          (((1 : ENNReal) * 2) / 4 * (2 * (1 : ENNReal) / 4)) ≠ ⊤ := by
        exact
          (by
            finiteness :
              (((1 : ENNReal) * 2) / 4 * (2 * (1 : ENNReal) / 4)) < ⊤).ne
      simpa using (ENNReal.toReal_eq_toReal_iff' hx hy).mp (by
        norm_num [ENNReal.toReal_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      )
    · rw [hys2]
      have hx : (((1 : ENNReal) * 2) / 4) ≠ ⊤ := by
        exact
          (by
            finiteness :
              (((1 : ENNReal) * 2) / 4) < ⊤).ne
      have hy :
          (((1 : ENNReal) * 2) / 4 * (2 * (2 : ENNReal) / 4)) ≠ ⊤ := by
        exact
          (by
            finiteness :
              (((1 : ENNReal) * 2) / 4 * (2 * (2 : ENNReal) / 4)) < ⊤).ne
      simpa using (ENNReal.toReal_eq_toReal_iff' hx hy).mp (by
        norm_num [ENNReal.toReal_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      )
  · rw [hxs2]
    rcases hys_cases with hys0 | hys1 | hys2
    · rw [hys0]
      norm_num [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    · rw [hys1]
      have hx : (((2 : ENNReal) * 1) / 4) ≠ ⊤ := by
        exact
          (by
            finiteness :
              (((2 : ENNReal) * 1) / 4) < ⊤).ne
      have hy :
          (((2 : ENNReal) * 2) / 4 * (2 * (1 : ENNReal) / 4)) ≠ ⊤ := by
        exact
          (by
            finiteness :
              (((2 : ENNReal) * 2) / 4 * (2 * (1 : ENNReal) / 4)) < ⊤).ne
      simpa using (ENNReal.toReal_eq_toReal_iff' hx hy).mp (by
        norm_num [ENNReal.toReal_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      )
    · rw [hys2]
      have hx : (((2 : ENNReal) * 2) / 4) ≠ ⊤ := by
        exact
          (by
            finiteness :
              (((2 : ENNReal) * 2) / 4) < ⊤).ne
      have hy :
          (((2 : ENNReal) * 2) / 4 * (2 * (2 : ENNReal) / 4)) ≠ ⊤ := by
        exact
          (by
            finiteness :
              (((2 : ENNReal) * 2) / 4 * (2 * (2 : ENNReal) / 4)) < ⊤).ne
      simpa using (ENNReal.toReal_eq_toReal_iff' hx hy).mp (by
        norm_num [ENNReal.toReal_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
      )

/-- The two real-valued Bernoulli coordinates are independent under the uniform law on
`Fin 2 × Fin 2`. -/
theorem indepFun_first_second :
    IndepFun first second uniformMeasure := by
  -- Proof comment: `IndepFun` reduces to factorization on rectangle events, which is exactly the
  -- finite four-point computation proved in `measure_preimage_inter`.
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  exact measure_preimage_inter s t

/-- Every singleton of the four-point Bernoulli space has positive
`uniformMeasure`-mass. -/
private theorem measure_singleton_ne_zero (ω : Fin 2 × Fin 2) :
    uniformMeasure ({ω} : Set (Fin 2 × Fin 2)) ≠ 0 := by
  rcases ω with ⟨i, j⟩
  simp [ProbabilityTheory.uniformOn_univ]

/-- Every singleton of the four-point Bernoulli space has `uniformMeasure`-mass
`1 / 4`. -/
private theorem measureReal_singleton (ω : Fin 2 × Fin 2) :
    (uniformMeasure : Measure (Fin 2 × Fin 2)).real ({ω} : Set (Fin 2 × Fin 2)) = (1 / 4 : ℝ) := by
  rcases ω with ⟨i, j⟩
  simp [Measure.real_def, ProbabilityTheory.uniformOn_univ]

/-- An almost-sure equality holds pointwise at every singleton of
positive `uniformMeasure`-mass. -/
private theorem eq_at_of_ae_eq_of_singleton_ne_zero {α : Type*} {f g : Fin 2 × Fin 2 → α}
    {ω : Fin 2 × Fin 2} (hfg : f =ᵐ[uniformMeasure] g)
    (hω : uniformMeasure ({ω} : Set (Fin 2 × Fin 2)) ≠ 0) :
    f ω = g ω := by
  by_contra hneq
  have hnull : uniformMeasure {x | f x ≠ g x} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hfg
  have hsubset : ({ω} : Set (Fin 2 × Fin 2)) ⊆ {x | f x ≠ g x} := by
    intro x hx
    simp [Set.mem_singleton_iff.mp hx, hneq]
  exact hω (measure_mono_null hsubset hnull)

/-- The first Bernoulli coordinate is not almost
everywhere constant for the uniform law on `Fin 2 × Fin 2`. -/
theorem first_not_ae_constant :
    ¬ ∃ c : ℝ, first =ᵐ[uniformMeasure] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have hnull : uniformMeasure {ω | first ω ≠ c} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hc
  have h00 : first ((0 : Fin 2), (0 : Fin 2)) = c := by
    by_contra hneq
    have hsubset :
        ({((0 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2)) ⊆
          {ω | first ω ≠ c} := by
      intro ω hω
      simp [Set.mem_singleton_iff.mp hω, hneq]
    exact measure_singleton_ne_zero ((0 : Fin 2), (0 : Fin 2)) (measure_mono_null hsubset hnull)
  have h10 : first ((1 : Fin 2), (0 : Fin 2)) = c := by
    by_contra hneq
    have hsubset :
        ({((1 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2)) ⊆
          {ω | first ω ≠ c} := by
      intro ω hω
      simp [Set.mem_singleton_iff.mp hω, hneq]
    exact measure_singleton_ne_zero ((1 : Fin 2), (0 : Fin 2)) (measure_mono_null hsubset hnull)
  -- Proof comment: the two positive-mass points force the putative constant to be both `0` and `1`.
  norm_num [first] at h00 h10
  linarith

/-- The second Bernoulli coordinate is not almost
everywhere constant for the uniform law on `Fin 2 × Fin 2`. -/
theorem second_not_ae_constant :
    ¬ ∃ c : ℝ, second =ᵐ[uniformMeasure] fun _ ↦ c := by
  rintro ⟨c, hc⟩
  have hnull : uniformMeasure {ω | second ω ≠ c} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hc
  have h00 : second ((0 : Fin 2), (0 : Fin 2)) = c := by
    by_contra hneq
    have hsubset :
        ({((0 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2)) ⊆
          {ω | second ω ≠ c} := by
      intro ω hω
      simp [Set.mem_singleton_iff.mp hω, hneq]
    exact measure_singleton_ne_zero ((0 : Fin 2), (0 : Fin 2)) (measure_mono_null hsubset hnull)
  have h01 : second ((0 : Fin 2), (1 : Fin 2)) = c := by
    by_contra hneq
    have hsubset :
        ({((0 : Fin 2), (1 : Fin 2))} : Set (Fin 2 × Fin 2)) ⊆
          {ω | second ω ≠ c} := by
      intro ω hω
      simp [Set.mem_singleton_iff.mp hω, hneq]
    exact measure_singleton_ne_zero ((0 : Fin 2), (1 : Fin 2)) (measure_mono_null hsubset hnull)
  -- Proof comment: again two positive-mass points pin the coordinate to incompatible values.
  norm_num [second] at h00 h01
  linarith

/-- On the Bernoulli product space, the coordinate maps `X` and `Y`
are measurable and independent under the uniform law. -/
theorem measurable_indepFun :
    Measurable first ∧
      Measurable second ∧
      IndepFun first second uniformMeasure := by
  -- Proof comment: package the three setup facts used repeatedly below.
  exact ⟨measurable_first, measurable_second,
    indepFun_first_second⟩

/-- Neither Bernoulli coordinate is almost surely constant under the uniform law. -/
theorem nontriviality :
    (¬ ∃ c : ℝ, first =ᵐ[uniformMeasure] fun _ ↦ c) ∧
      (¬ ∃ c : ℝ, second =ᵐ[uniformMeasure] fun _ ↦ c) := by
  -- Proof comment: combine the two one-coordinate nontriviality statements.
  exact ⟨first_not_ae_constant, second_not_ae_constant⟩

/-- The generated `σ`-algebras of the two coordinates are independent
under the uniform law. -/
private theorem iIndep_coordinateSubalgebras :
    iIndep coordinateSubalgebras uniformMeasure := by
  let f : Bool → Fin 2 × Fin 2 → ℝ
    | false => first
    | true => second
  have hf : iIndepFun f uniformMeasure := by
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hSets
    have hS : ∀ S : Finset Bool, S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = {false, true} := by
      decide
    rcases hS S with rfl | rfl | rfl | rfl
    · -- Proof comment: the empty intersection and empty product both reduce to `1`.
      simp
    · -- Proof comment: a singleton family is independent for tautological reasons.
      simp
    · -- Proof comment: the other singleton case is identical.
      simp
    · -- Proof comment: the two-element family is the pairwise independence computation above.
      rw [Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_insert,
        Finset.prod_singleton]
      · simpa [f, Set.inter_comm] using
          measure_preimage_inter (sets false) (sets true)
      · simp
  -- Proof comment: the generated `σ`-algebras are exactly the comaps of the two coordinate maps.
  change
    iIndep
      (fun b ↦
        match b with
        | false => MeasurableSpace.comap first inferInstance
        | true => MeasurableSpace.comap second inferInstance)
      uniformMeasure
  have hSpaces :
      (fun x ↦ MeasurableSpace.comap (f x) inferInstance) =
        (fun b ↦
          match b with
          | false => MeasurableSpace.comap first inferInstance
          | true => MeasurableSpace.comap second inferInstance) := by
    funext b
    cases b <;> rfl
  simpa [hSpaces] using hf.iIndep

/-- Each coordinate-generated `σ`-algebra lies below `σ(X, Y)`. -/
private theorem coordinateSubalgebras_le_pairConditioning :
    ∀ b, coordinateSubalgebras b ≤ pairConditioning := by
  intro b
  have hpair :
      Measurable[pairConditioning]
        (fun ω ↦ (first ω, second ω)) :=
    Measurable.of_comap_le le_rfl
  cases b
  · -- Proof comment: the first coordinate is obtained by composing the pair map with `Prod.fst`.
    simpa [coordinateSubalgebras, Function.comp_def] using
      (measurable_fst.comp hpair).comap_le
  · -- Proof comment: the second coordinate is obtained by composing the pair map with `Prod.snd`.
    simpa [coordinateSubalgebras, Function.comp_def] using
      (measurable_snd.comp hpair).comap_le

/-- The conditioning `σ`-algebras satisfy
`⊥ ≤ σ(X + Y) ≤ σ(X, Y)`, and the generated `σ`-algebras `σ(X)` and `σ(Y)` are conditionally
independent given `⊥`. -/
theorem conditionallyIndependent_given_bot :
    ((⊥ : MeasurableSpace (Fin 2 × Fin 2)) ≤ sumConditioning) ∧
      sumConditioning ≤ pairConditioning ∧
      IsConditionallyIndependent (⊥ : MeasurableSpace (Fin 2 × Fin 2))
        coordinateSubalgebras uniformMeasure := by
  have hAmbient :
      ∀ b, coordinateSubalgebras b ≤
        (inferInstance : MeasurableSpace (Fin 2 × Fin 2)) := by
    intro b
    cases b
    · simpa [coordinateSubalgebras] using
        measurable_first.comap_le
    · simpa [coordinateSubalgebras] using
        measurable_second.comap_le
  -- Ordinary independence gives conditional independence given the trivial `σ`-algebra.
  refine ⟨bot_le, sumConditioning_le_pairConditioning, ?_⟩
  exact ProbabilityTheory.iIndep.isConditionallyIndependent_bot hAmbient
    iIndep_coordinateSubalgebras

/-- Conditioning on `σ(X, Y)` makes the factorization immediate because
both generated coordinate `σ`-algebras lie below `σ(X, Y)`. -/
theorem conditionallyIndependent_given_pair :
    IsConditionallyIndependent pairConditioning
      coordinateSubalgebras uniformMeasure := by
  exact IsConditionallyIndependent.of_le pairConditioning_le
    coordinateSubalgebras_le_pairConditioning

/-- Swapping the two Bernoulli coordinates preserves the uniform law on
the four-point space. -/
private theorem map_swap_uniformMeasure : Measure.map Prod.swap uniformMeasure = uniformMeasure := by
  -- Proof comment: `uniformMeasure` is normalized counting measure on a finite set, and `Prod.swap` is a
  -- bijection, so it preserves the underlying counting measure.
  ext s hs
  rw [Measure.map_apply measurable_swap hs, ProbabilityTheory.uniformOn_univ,
    ProbabilityTheory.uniformOn_univ]
  have hpreimage : Prod.swap ⁻¹' s = Prod.swap '' s := by
    ext ω
    constructor
    · intro hω
      exact ⟨Prod.swap ω, hω, by simp⟩
    · rintro ⟨ω', hω', rfl⟩
      simpa using hω'
  rw [hpreimage]
  have hcount : Measure.count (Prod.swap '' s) = Measure.count s := by
    simpa using Measure.count_injective_image Prod.swap_injective s
  rw [hcount]

/-- Every `σ(X + Y)`-measurable event is invariant under swapping the
two Bernoulli coordinates. -/
private theorem preimage_swap_eq_of_sumConditioning_measurableSet {S : Set (Fin 2 × Fin 2)}
    (hS : MeasurableSet[sumConditioning] S) :
    Prod.swap ⁻¹' S = S := by
  -- Proof comment: a `σ(X + Y)`-measurable set is the preimage of a Borel set under the sum map,
  -- and the sum map is unchanged by swapping the two coordinates.
  rcases hS with ⟨T, hT, rfl⟩
  ext ω
  simp [first, second, add_comm]

/-- The zero-events of the first and second Bernoulli coordinates have
the same `uniformMeasure`-mass against every `σ(X + Y)`-measurable test event. -/
private theorem measure_inter_firstZero_eq_secondZero
    {S : Set (Fin 2 × Fin 2)} (hS : MeasurableSet[sumConditioning] S) :
    uniformMeasure ({ω | first ω = 0} ∩ S) =
      uniformMeasure ({ω | second ω = 0} ∩ S) := by
  -- Proof comment: swapping turns `{X = 0}` into `{Y = 0}` and fixes every
  -- `σ(X + Y)`-measurable test event.
  have hFirstZero :
      Prod.swap ⁻¹' {ω : Fin 2 × Fin 2 | first ω = 0} =
        {ω : Fin 2 × Fin 2 | second ω = 0} := by
    ext ω
    simp [first, second]
  have hSwapS : Prod.swap ⁻¹' S = S := preimage_swap_eq_of_sumConditioning_measurableSet hS
  have hMeas :
      MeasurableSet ({ω : Fin 2 × Fin 2 | first ω = 0} ∩ S) := by
    simpa using
      (MeasurableSet.of_discrete :
        MeasurableSet ({ω : Fin 2 × Fin 2 | first ω = 0} ∩ S))
  calc
    uniformMeasure ({ω | first ω = 0} ∩ S) =
        Measure.map Prod.swap uniformMeasure ({ω | first ω = 0} ∩ S) := by
      rw [map_swap_uniformMeasure]
    _ = uniformMeasure (Prod.swap ⁻¹' ({ω | first ω = 0} ∩ S)) := by
      rw [Measure.map_apply measurable_swap hMeas]
    _ = uniformMeasure (Prod.swap ⁻¹' {ω | first ω = 0} ∩ Prod.swap ⁻¹' S) := by
      rw [Set.preimage_inter]
    _ = uniformMeasure ({ω | second ω = 0} ∩ S) := by
      rw [hFirstZero, hSwapS]

/-- The conditional probabilities of the zero-events `{X = 0}` and
`{Y = 0}` agree almost surely given `σ(X + Y)`. -/
private theorem condProb_firstZero_ae_eq_secondZero_given_sum :
    uniformMeasure⟦{ω | first ω = 0} | sumConditioning⟧ =ᵐ[uniformMeasure]
      uniformMeasure⟦{ω | second ω = 0} | sumConditioning⟧ := by
  let A : Set (Fin 2 × Fin 2) := {ω | first ω = 0}
  let B : Set (Fin 2 × Fin 2) := {ω | second ω = 0}
  have hAmeas : MeasurableSet A := by
    simpa [A] using (MeasurableSet.of_discrete : MeasurableSet A)
  have hBmeas : MeasurableSet B := by
    simpa [B] using (MeasurableSet.of_discrete : MeasurableSet B)
  have hAint : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) uniformMeasure := by
    -- Proof comment: indicator functions of bounded events are integrable under the probability
    -- measure `uniformMeasure`.
    exact (integrable_const 1).indicator hAmeas
  have hBint : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) uniformMeasure := by
    -- Proof comment: the second zero-event has the same finite-measure integrability property.
    exact (integrable_const 1).indicator hBmeas
  have hEq :
      uniformMeasure⟦B | sumConditioning⟧ =ᵐ[uniformMeasure]
        uniformMeasure⟦A | sumConditioning⟧ := by
    -- Proof comment: conditional expectation is characterized by matching integrals on all
    -- `σ(X + Y)`-measurable test events, and the swap symmetry identifies those test integrals.
    refine ae_eq_condExp_of_forall_setIntegral_eq sumConditioning_le hAint
      (fun s hs hμs ↦ integrable_condExp.integrableOn) ?_
      stronglyMeasurable_condExp.aestronglyMeasurable
    intro s hs hμs
    rw [setIntegral_condExp sumConditioning_le hBint hs]
    have hEqMeasure :
        uniformMeasure (A ∩ s) = uniformMeasure (B ∩ s) :=
      measure_inter_firstZero_eq_secondZero hs
    have hEqReal :
        (uniformMeasure : Measure (Fin 2 × Fin 2)).real (A ∩ s) =
          (uniformMeasure : Measure (Fin 2 × Fin 2)).real (B ∩ s) := by
      simpa [Measure.real_def] using congrArg ENNReal.toReal hEqMeasure
    calc
      ∫ x in s, B.indicator (fun _ ↦ (1 : ℝ)) x ∂uniformMeasure =
          (uniformMeasure : Measure (Fin 2 × Fin 2)).real (B ∩ s) := by
        simp [B, hBmeas, Set.inter_comm]
      _ = (uniformMeasure : Measure (Fin 2 × Fin 2)).real (A ∩ s) := hEqReal.symm
      _ = ∫ x in s, A.indicator (fun _ ↦ (1 : ℝ)) x ∂uniformMeasure := by
        simp [A, hAmeas, Set.inter_comm]
  simpa [A, B] using hEq.symm

/-- A real-valued `σ(X + Y)`-measurable function takes the same value on
the two points of the sum-one fiber. -/
private theorem eq_on_sumOneFiber_of_measurable {f : Fin 2 × Fin 2 → ℝ}
    (hf : Measurable[sumConditioning] f) :
    f ((0 : Fin 2), (1 : Fin 2)) = f ((1 : Fin 2), (0 : Fin 2)) := by
  -- Proof comment: the level set through `(0,1)` is `σ(X + Y)`-measurable, hence swap-invariant.
  let T : Set (Fin 2 × Fin 2) := {ω | f ω = f ((0 : Fin 2), (1 : Fin 2))}
  have hT : MeasurableSet[sumConditioning] T := by
    exact hf (measurableSet_singleton _)
  have hSwapT : Prod.swap ⁻¹' T = T := preimage_swap_eq_of_sumConditioning_measurableSet hT
  have hMem : ((0 : Fin 2), (1 : Fin 2)) ∈ T := by
    simp [T]
  have hSwapMem : ((1 : Fin 2), (0 : Fin 2)) ∈ T := by
    have : ((1 : Fin 2), (0 : Fin 2)) ∈ Prod.swap ⁻¹' T := by
      simpa using hMem
    simpa [hSwapT] using this
  simpa [T] using hSwapMem.symm

/-- Conditional independence fails at the intermediate conditioning
`σ(X + Y)`. -/
theorem not_conditionallyIndependent_given_sum :
    ¬ IsConditionallyIndependent sumConditioning
      coordinateSubalgebras uniformMeasure := by
  -- Swap symmetry identifies the two conditional probabilities on the fiber `{X + Y = 1}`.
  intro hCond
  let A : Set (Fin 2 × Fin 2) := {ω | first ω = 0}
  let B : Set (Fin 2 × Fin 2) := {ω | second ω = 0}
  let C : Set (Fin 2 × Fin 2) := {ω | first ω + second ω = 1}
  let E : Bool → Set (Fin 2 × Fin 2)
    | false => A
    | true => B
  let pA : Fin 2 × Fin 2 → ℝ := uniformMeasure⟦A | sumConditioning⟧
  let pB : Fin 2 × Fin 2 → ℝ := uniformMeasure⟦B | sumConditioning⟧
  let pAB : Fin 2 × Fin 2 → ℝ := uniformMeasure⟦A ∩ B | sumConditioning⟧
  have hAmeas : MeasurableSet A := by
    simpa [A] using (MeasurableSet.of_discrete : MeasurableSet A)
  have hBmeas : MeasurableSet B := by
    simpa [B] using (MeasurableSet.of_discrete : MeasurableSet B)
  have hABmeas : MeasurableSet (A ∩ B) := hAmeas.inter hBmeas
  have hAσ : MeasurableSet[coordinateSubalgebras false] A := by
    refine ⟨{0}, measurableSet_singleton _, ?_⟩
    ext ω
    simp [A, first]
  have hBσ : MeasurableSet[coordinateSubalgebras true] B := by
    refine ⟨{0}, measurableSet_singleton _, ?_⟩
    ext ω
    simp [B, second]
  have hCσ : MeasurableSet[sumConditioning] C := by
    refine ⟨{1}, measurableSet_singleton _, ?_⟩
    ext ω
    simp [C, first, second]
  have hCmeas : MeasurableSet C := by
    simpa [C] using (MeasurableSet.of_discrete : MeasurableSet C)
  let cFiber : Finset (Fin 2 × Fin 2) := {((0 : Fin 2), (1 : Fin 2)), ((1 : Fin 2), (0 : Fin 2))}
  have hCFiber : (cFiber : Set (Fin 2 × Fin 2)) = C := by
    ext ω
    rcases ω with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [cFiber, C, first,
      second]
  have hAint : Integrable (A.indicator (fun _ ↦ (1 : ℝ))) uniformMeasure := by
    -- Proof comment: event indicators are integrable under the probability measure `uniformMeasure`.
    exact (integrable_const 1).indicator hAmeas
  have hBint : Integrable (B.indicator (fun _ ↦ (1 : ℝ))) uniformMeasure := by
    -- Proof comment: the second zero-event is handled identically.
    exact (integrable_const 1).indicator hBmeas
  have hABint : Integrable ((A ∩ B).indicator (fun _ ↦ (1 : ℝ))) uniformMeasure := by
    -- Proof comment: the intersection event is still bounded on a finite-measure space.
    exact (integrable_const 1).indicator hABmeas
  have hpAmeas : Measurable[sumConditioning] pA := by
    dsimp [pA]
    exact stronglyMeasurable_condExp.measurable
  have hpBmeas : Measurable[sumConditioning] pB := by
    dsimp [pB]
    exact stronglyMeasurable_condExp.measurable
  have hpABmeas : Measurable[sumConditioning] pAB := by
    dsimp [pAB]
    exact stronglyMeasurable_condExp.measurable
  have hpAFiber :
      pA ((0 : Fin 2), (1 : Fin 2)) = pA ((1 : Fin 2), (0 : Fin 2)) :=
    eq_on_sumOneFiber_of_measurable hpAmeas
  have hpBFiber :
      pB ((0 : Fin 2), (1 : Fin 2)) = pB ((1 : Fin 2), (0 : Fin 2)) :=
    eq_on_sumOneFiber_of_measurable hpBmeas
  have hpABFiber :
      pAB ((0 : Fin 2), (1 : Fin 2)) = pAB ((1 : Fin 2), (0 : Fin 2)) :=
    eq_on_sumOneFiber_of_measurable hpABmeas
  have hEqPoint :
      pA ((0 : Fin 2), (1 : Fin 2)) = pB ((0 : Fin 2), (1 : Fin 2)) := by
    exact eq_at_of_ae_eq_of_singleton_ne_zero
      (by simpa [A, B, pA, pB] using condProb_firstZero_ae_eq_secondZero_given_sum)
      (measure_singleton_ne_zero ((0 : Fin 2), (1 : Fin 2)))
  have hFactor :
      pAB =ᵐ[uniformMeasure] fun ω ↦ pA ω * pB ω := by
    have hProd :
        uniformMeasure⟦⋂ i ∈ ({false, true} : Finset Bool), E i | sumConditioning⟧ =ᵐ[uniformMeasure]
          ∏ i ∈ ({false, true} : Finset Bool), uniformMeasure⟦E i | sumConditioning⟧ := by
      exact hCond.2.2 ({false, true} : Finset Bool) fun i hi ↦ by
        cases i
        · simpa [E] using hAσ
        · simpa [E] using hBσ
    have hInterE :
        (⋂ i ∈ ({false, true} : Finset Bool), E i) = A ∩ B := by
      ext ω
      simp [E]
    rw [hInterE] at hProd
    have hProd' :
        uniformMeasure⟦A ∩ B | sumConditioning⟧ =ᵐ[uniformMeasure]
          (uniformMeasure⟦A | sumConditioning⟧ *
            uniformMeasure⟦B | sumConditioning⟧) := by
      simpa [E, Finset.prod_insert, Finset.prod_singleton] using hProd
    filter_upwards [hProd'] with ω hω
    exact hω
  have hFactorPoint :
      pAB ((0 : Fin 2), (1 : Fin 2)) =
        pA ((0 : Fin 2), (1 : Fin 2)) * pB ((0 : Fin 2), (1 : Fin 2)) := by
    exact eq_at_of_ae_eq_of_singleton_ne_zero hFactor
      (measure_singleton_ne_zero ((0 : Fin 2), (1 : Fin 2)))
  have hIntegralA :
      ∫ x in C, pA x ∂uniformMeasure = (1 / 4 : ℝ) := by
    dsimp [pA]
    rw [setIntegral_condExp sumConditioning_le hAint hCσ]
    rw [← hCFiber, MeasureTheory.setIntegral_finset cFiber hAint.integrableOn]
    simp [cFiber, A, measureReal_singleton, first]
  have hpAint : Integrable pA uniformMeasure := by
    dsimp [pA]
    exact integrable_condExp
  have hIntegralAConst :
      ∫ x in C, pA x ∂uniformMeasure = (1 / 2 : ℝ) * pA ((0 : Fin 2), (1 : Fin 2)) := by
    calc
      ∫ x in C, pA x ∂uniformMeasure =
          (1 / 4 : ℝ) * pA ((0 : Fin 2), (1 : Fin 2)) +
            (1 / 4 : ℝ) * pA ((1 : Fin 2), (0 : Fin 2)) := by
        rw [← hCFiber, MeasureTheory.setIntegral_finset cFiber hpAint.integrableOn]
        simp [cFiber, measureReal_singleton]
      _ = (1 / 2 : ℝ) * pA ((0 : Fin 2), (1 : Fin 2)) := by
        linarith [hpAFiber]
  have hpAValue :
      pA ((0 : Fin 2), (1 : Fin 2)) = (1 / 2 : ℝ) := by
    linarith
  have hpBValue :
      pB ((0 : Fin 2), (1 : Fin 2)) = (1 / 2 : ℝ) := by
    linarith
  have hIntegralAB :
      ∫ x in C, pAB x ∂uniformMeasure = (0 : ℝ) := by
    dsimp [pAB]
    rw [setIntegral_condExp sumConditioning_le hABint hCσ]
    rw [← hCFiber, MeasureTheory.setIntegral_finset cFiber hABint.integrableOn]
    simp [cFiber, A, B, measureReal_singleton, first, second]
  have hpABint : Integrable pAB uniformMeasure := by
    dsimp [pAB]
    exact integrable_condExp
  have hIntegralABConst :
      ∫ x in C, pAB x ∂uniformMeasure = (1 / 2 : ℝ) * pAB ((0 : Fin 2), (1 : Fin 2)) := by
    calc
      ∫ x in C, pAB x ∂uniformMeasure =
          (1 / 4 : ℝ) * pAB ((0 : Fin 2), (1 : Fin 2)) +
            (1 / 4 : ℝ) * pAB ((1 : Fin 2), (0 : Fin 2)) := by
        rw [← hCFiber, MeasureTheory.setIntegral_finset cFiber hpABint.integrableOn]
        simp [cFiber, measureReal_singleton]
      _ = (1 / 2 : ℝ) * pAB ((0 : Fin 2), (1 : Fin 2)) := by
        linarith [hpABFiber]
  have hpABZero :
      pAB ((0 : Fin 2), (1 : Fin 2)) = 0 := by
    linarith
  have hpABQuarter :
      pAB ((0 : Fin 2), (1 : Fin 2)) = (1 / 4 : ℝ) := by
    nlinarith [hFactorPoint, hpAValue, hpBValue]
  linarith

end BernoulliPair

/-- Two measurable, independent real random variables under the probability measure `μ`,
neither almost surely constant, witness failure of monotonicity if their generated `σ`-algebras
are conditionally independent at `⊥` and `σ(X, Y)` and fail conditional independence at the
intermediate `σ`-algebra `σ(X + Y)`. -/
structure ConditionalIndependenceNotMonotoneWitness
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) : Prop where
  measurable_X : Measurable X
  measurable_Y : Measurable Y
  indepFun_X_Y : IndepFun X Y μ
  X_not_ae_constant : ¬ ∃ c : ℝ, X =ᵐ[μ] fun _ ↦ c
  Y_not_ae_constant : ¬ ∃ c : ℝ, Y =ᵐ[μ] fun _ ↦ c
  bot_le_sumConditioning :
    (⊥ : MeasurableSpace Ω) ≤ MeasurableSpace.comap (X + Y) inferInstance
  sumConditioning_le_pairConditioning :
    MeasurableSpace.comap (X + Y) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance
  condIndependent_given_bot :
    IsConditionallyIndependent (⊥ : MeasurableSpace Ω)
      (fun
        | false => MeasurableSpace.comap X inferInstance
        | true => MeasurableSpace.comap Y inferInstance) μ
  condIndependent_given_pair :
    IsConditionallyIndependent
      (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance)
      (fun
        | false => MeasurableSpace.comap X inferInstance
        | true => MeasurableSpace.comap Y inferInstance) μ
  not_condIndependent_given_sum :
    ¬ IsConditionallyIndependent
      (MeasurableSpace.comap (X + Y) inferInstance)
      (fun
        | false => MeasurableSpace.comap X inferInstance
        | true => MeasurableSpace.comap Y inferInstance) μ

/-- Under the uniform law on `Fin 2 × Fin 2`, the Bernoulli coordinates give a witness
to the failure of monotonicity of conditional independence. Their generated `σ`-algebras
are conditionally independent given the trivial or joint `σ`-algebra and fail conditional
independence given the `σ`-algebra of their sum. -/
def ConditionalIndependenceNotMonotoneWitness.bernoulliPair :
    ConditionalIndependenceNotMonotoneWitness (Fin 2 × Fin 2) BernoulliPair.uniformMeasure
      BernoulliPair.first BernoulliPair.second := by
  rcases BernoulliPair.measurable_indepFun with ⟨hX, hY, hIndep⟩
  rcases BernoulliPair.nontriviality with ⟨hXnontrivial, hYnontrivial⟩
  rcases BernoulliPair.conditionallyIndependent_given_bot with ⟨h12, h23, hBot⟩
  refine
    ⟨hX, hY, hIndep, hXnontrivial, hYnontrivial, h12, h23, hBot,
      BernoulliPair.conditionallyIndependent_given_pair,
      BernoulliPair.not_conditionallyIndependent_given_sum⟩

/-- There is no monotonicity for conditional independence with respect to the
conditioning `σ`-algebra. More precisely, there exists a probability space carrying nontrivial
independent real random variables `X` and `Y` such that, with `𝓕₁ = ⊥`,
`𝓕₂ = σ(X + Y)`, and `𝓕₃ = σ(X, Y)`, the generated `σ`-algebras `σ(X)` and `σ(Y)` are
conditionally independent given `𝓕₁` and given `𝓕₃`, but not given `𝓕₂`. -/
theorem exists_conditionalIndependence_not_monotone :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (X Y : Ω → ℝ), ConditionalIndependenceNotMonotoneWitness Ω μ X Y :=
  ⟨Fin 2 × Fin 2, inferInstance, BernoulliPair.uniformMeasure, inferInstance,
    BernoulliPair.first, BernoulliPair.second,
    ConditionalIndependenceNotMonotoneWitness.bernoulliPair⟩

end ProbabilityTheory
