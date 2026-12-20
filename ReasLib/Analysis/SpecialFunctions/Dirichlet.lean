/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.OneVariable.Darboux
public import ReasLib.Analysis.BoxIntegral.Riemann
public import ReasLib.Analysis.Calculus.Darboux

public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.NormNum

/-!
# The Dirichlet function

The indicator of the rationals is discontinuous everywhere because rationals
and irrationals are both dense. On `[0, 1]` its lower and upper Darboux
integrals are zero and one respectively. Rational and irrational choices of
tags also give distinct Riemann sums on arbitrarily fine partitions.

The complementary indicator cannot be the derivative of an everywhere
differentiable function, since derivatives have the intermediate value property.

## References

* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis*, Sections 3.2,
  5.1, 6.2 and 6.3.
* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 4.
-/

public section

open Filter
open scoped Topology Rat

namespace Real

/-- The Dirichlet function is 1 at rational real numbers and 0 at irrational real numbers. -/
noncomputable def dirichlet (x : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ q : ℚ, (q : ℝ) = x then 1 else 0

/-- The Dirichlet function has value 1 at every real number represented by a rational. -/
lemma dirichlet_value_rational {x : ℝ}
    (hx : ∃ q : ℚ, (q : ℝ) = x) : dirichlet x = 1 := by
  classical
  simp [dirichlet, hx]

/-- The Dirichlet function has value 0 at every real number not represented by a rational. -/
lemma dirichlet_value_irrational {x : ℝ}
    (hx : ¬ ∃ q : ℚ, (q : ℝ) = x) : dirichlet x = 0 := by
  classical
  simp [dirichlet, hx]

/-- The Dirichlet function is discontinuous at every real number. -/
lemma not_continuousAt_dirichlet (c : ℝ) : ¬ ContinuousAt dirichlet c := by
  classical
  intro hc
  by_cases hrat : ∃ q : ℚ, (q : ℝ) = c
  · obtain ⟨u, hu_irr, hu_tend⟩ :=
      mem_closure_iff_seq_limit.1 (dense_irrational c)
    have hconst : ∀ n, dirichlet (u n) = (0 : ℝ) := by
      intro n
      have hnot : ¬ ∃ q : ℚ, (q : ℝ) = u n := by
        simpa [Irrational] using hu_irr n
      simpa using dirichlet_value_irrational (x := u n) hnot
    have hcomp := hc.tendsto.comp hu_tend
    have hlim_zero :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (dirichlet c)) := by
      convert hcomp using 1
      · funext n
        simp [Function.comp, hconst]
    have hrat_val : dirichlet c = 1 := dirichlet_value_rational hrat
    have hzero :
        (0 : ℝ) = dirichlet c :=
      tendsto_nhds_unique (f := fun _ : ℕ => (0 : ℝ)) tendsto_const_nhds hlim_zero
    have : (0 : ℝ) = (1 : ℝ) := hzero.trans hrat_val
    exact (by norm_num : (0 : ℝ) ≠ 1) this
  · have hdc : dirichlet c = 0 := dirichlet_value_irrational hrat
    obtain ⟨q, _, _, hv_tend⟩ := exists_seq_rat_strictMono_tendsto c
    let v : ℕ → ℝ := fun n => (q n : ℝ)
    have hv_rat (n : ℕ) : ∃ r : ℚ, (r : ℝ) = v n := ⟨q n, rfl⟩
    have hconst : ∀ n, dirichlet (v n) = (1 : ℝ) := by
      intro n
      obtain ⟨q, hq⟩ := hv_rat n
      simpa [hq] using dirichlet_value_rational (x := v n) ⟨q, hq⟩
    have hcomp : Tendsto (fun n => dirichlet (v n)) atTop (𝓝 (dirichlet c)) :=
      hc.tendsto.comp hv_tend
    have hlim_one :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (dirichlet c)) := by
      convert hcomp using 1
      · funext n
        simp [hconst]
    have hone :
        (1 : ℝ) = dirichlet c :=
      tendsto_nhds_unique (f := fun _ : ℕ => (1 : ℝ)) tendsto_const_nhds hlim_one
    have : (1 : ℝ) = (0 : ℝ) := hone.trans hdc
    exact (by norm_num : (1 : ℝ) ≠ 0) this

end Real


@[expose] public section

variable {a b : ℝ}

open scoped BigOperators

/-- The set of real numbers represented by rational numbers. -/
def realRationals : Set ℝ :=
  Set.range fun q : ℚ => (q : ℝ)

/-- A real number belongs to the rational subset precisely when it is a rational cast. -/
@[simp] lemma mem_realRationals (x : ℝ) :
    x ∈ realRationals ↔ ∃ q : ℚ, (q : ℝ) = x := Iff.rfl

/-- The complementary Dirichlet function is zero at rational reals and one at irrational reals. -/
noncomputable def Real.irrationalIndicator (x : ℝ) : ℝ := by
  classical
  exact if x ∈ realRationals then 0 else 1

/-- The complementary Dirichlet function vanishes on the rational subset of the reals. -/
lemma Real.irrationalIndicator_of_mem_realRationals {x : ℝ} (hx : x ∈ realRationals) :
    Real.irrationalIndicator x = 0 := by
  classical
  simp [Real.irrationalIndicator, hx]

/-- The complementary Dirichlet function equals one off the rational subset of the reals. -/
lemma Real.irrationalIndicator_of_notMem_realRationals {x : ℝ} (hx : x ∉ realRationals) :
    Real.irrationalIndicator x = 1 := by
  classical
  simp [Real.irrationalIndicator, hx]

/-- No differentiable real function has the complementary Dirichlet function as its derivative
at every real point, since it fails the Darboux intermediate value property. -/
theorem Real.not_exists_hasDerivAt_irrationalIndicator :
    ¬ ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ ∀ x, HasDerivAt f (Real.irrationalIndicator x) x := by
  rintro ⟨f, hf, hderiv⟩
  obtain ⟨b, hb_irr, hb0, _⟩ := exists_irrational_btwn (show (0 : ℝ) < 1 by norm_num)
  have h0mem : (0 : ℝ) ∈ realRationals := ⟨0, by simp⟩
  have hbmem : b ∉ realRationals := by
    simpa [realRationals, Irrational] using hb_irr
  have hzero : deriv f 0 = 0 :=
    (hderiv 0).deriv.trans (Real.irrationalIndicator_of_mem_realRationals h0mem)
  have hone : deriv f b = 1 :=
    (hderiv b).deriv.trans (Real.irrationalIndicator_of_notMem_realRationals hbmem)
  have hy : deriv f 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < deriv f b := by
    rw [hzero, hone]
    norm_num
  obtain ⟨c, _, hc⟩ := darboux_deriv hb0 hf.differentiableOn hf.differentiableAt
    hf.differentiableAt (Or.inl hy)
  have hhalf : Real.irrationalIndicator c = (1 / 2 : ℝ) := (hderiv c).deriv.symm.trans hc
  by_cases hcrat : c ∈ realRationals
  · rw [Real.irrationalIndicator_of_mem_realRationals hcrat] at hhalf
    norm_num at hhalf
  · rw [Real.irrationalIndicator_of_notMem_realRationals hcrat] at hhalf
    norm_num at hhalf

/-- The Dirichlet function is the indicator of the rational subset of the real numbers. -/
@[simp] lemma Real.dirichlet_apply (x : ℝ) :
    Real.dirichlet x = (by
      classical
      exact if x ∈ realRationals then 1 else 0) := by
  classical
  rfl

/-- The Dirichlet function is the indicator of the range of the rational cast into `ℝ`. -/
theorem Real.dirichlet_eq_indicator :
    Real.dirichlet = (Set.range ((↑) : ℚ → ℝ)).indicator (1 : ℝ → ℝ) := by
  funext x
  by_cases hx : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [Set.indicator_of_mem hx]
    exact Real.dirichlet_value_rational hx
  · rw [Set.indicator_of_notMem hx]
    exact Real.dirichlet_value_irrational hx

/-- The Dirichlet function takes values in the closed unit interval. -/
lemma dirichletFunction_bounds (x : ℝ) :
    0 ≤ Real.dirichlet x ∧ Real.dirichlet x ≤ 1 := by
  classical
  by_cases hx : x ∈ realRationals
  · simp [Real.dirichlet_apply, hx]
  · simp [Real.dirichlet_apply, hx]

private lemma dirichlet_subinterval_has_rat_irr (P : IntervalPartition a b) (i : Fin P.n) :
    (∃ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
        x ∈ realRationals) ∧
      (∃ x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ),
        x ∉ realRationals) := by
  classical
  have hlt : P.points (Fin.castSucc i) < P.points i.succ :=
    P.mono (Fin.castSucc_lt_succ (i := i))
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
  have hqIcc : (q : ℝ) ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
    ⟨le_of_lt hq1, le_of_lt hq2⟩
  have hqmem : (q : ℝ) ∈ realRationals := by
    exact ⟨q, rfl⟩
  obtain ⟨x, hxirr, hx1, hx2⟩ := exists_irrational_btwn hlt
  have hxIcc : x ∈ Set.Icc (P.points (Fin.castSucc i)) (P.points i.succ) :=
    ⟨le_of_lt hx1, le_of_lt hx2⟩
  have hxmem : x ∉ realRationals := by
    simpa [realRationals, Irrational] using hxirr
  exact ⟨⟨(q : ℝ), hqIcc, hqmem⟩, ⟨x, hxIcc, hxmem⟩⟩

/-- On every nondegenerate partition subinterval, the Dirichlet function has infimum zero and supremum one. -/
lemma dirichlet_tags_eq (P : IntervalPartition a b) (i : Fin P.n) :
    lowerTag Real.dirichlet P i = 0 ∧
      upperTag Real.dirichlet P i = 1 := by
  classical
  rcases dirichlet_subinterval_has_rat_irr P i with
    ⟨⟨x1, hx1Icc, hx1rat⟩, ⟨x0, hx0Icc, hx0irr⟩⟩
  have hnonempty :
      (Real.dirichlet '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)).Nonempty := by
    refine ⟨Real.dirichlet x1, ?_⟩
    exact ⟨x1, hx1Icc, rfl⟩
  have hbelow :
      BddBelow (Real.dirichlet '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) := by
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨x, hxIcc, rfl⟩
    exact (dirichletFunction_bounds x).1
  have habove :
      BddAbove (Real.dirichlet '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) := by
    refine ⟨1, ?_⟩
    intro y hy
    rcases hy with ⟨x, hxIcc, rfl⟩
    exact (dirichletFunction_bounds x).2
  have hx0mem :
      (0 : ℝ) ∈ Real.dirichlet '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ) := by
    refine ⟨x0, hx0Icc, ?_⟩
    simp [Real.dirichlet_apply, hx0irr]
  have hlow_le : lowerTag Real.dirichlet P i ≤ 0 := by
    have : sInf (Real.dirichlet '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) ≤ 0 := by
      exact csInf_le hbelow hx0mem
    simpa [lowerTag] using this
  have hlow_ge : 0 ≤ lowerTag Real.dirichlet P i := by
    have : 0 ≤ sInf (Real.dirichlet '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) := by
      refine le_csInf hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hxIcc, rfl⟩
      exact (dirichletFunction_bounds x).1
    simpa [lowerTag] using this
  have hlow : lowerTag Real.dirichlet P i = 0 := by
    exact le_antisymm hlow_le hlow_ge
  have hx1mem :
      (1 : ℝ) ∈ Real.dirichlet '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ) := by
    refine ⟨x1, hx1Icc, ?_⟩
    simp [Real.dirichlet_apply, hx1rat]
  have hupp_ge : 1 ≤ upperTag Real.dirichlet P i := by
    have : (1 : ℝ) ≤ sSup (Real.dirichlet '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) := by
      exact le_csSup habove hx1mem
    simpa [upperTag] using this
  have hupp_le : upperTag Real.dirichlet P i ≤ 1 := by
    have : sSup (Real.dirichlet '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) ≤ 1 := by
      refine csSup_le hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hxIcc, rfl⟩
      exact (dirichletFunction_bounds x).2
    simpa [upperTag] using this
  have hupp : upperTag Real.dirichlet P i = 1 := by
    exact le_antisymm hupp_le hupp_ge
  exact ⟨hlow, hupp⟩

/-- Every partition of the unit interval has lower Dirichlet sum zero and upper Dirichlet sum one. -/
lemma dirichlet_darboux_sums (P : IntervalPartition 0 1) :
    lowerDarbouxSum Real.dirichlet P = 0 ∧
      upperDarbouxSum Real.dirichlet P = 1 := by
  classical
  have hlow : ∀ i : Fin P.n, lowerTag Real.dirichlet P i = 0 :=
    fun i => (dirichlet_tags_eq P i).1
  have hupp : ∀ i : Fin P.n, upperTag Real.dirichlet P i = 1 :=
    fun i => (dirichlet_tags_eq P i).2
  constructor
  · simp [lowerDarbouxSum, hlow]
  · calc
      upperDarbouxSum Real.dirichlet P
          = ∑ i : Fin P.n, 1 * P.delta i := by
              simp [upperDarbouxSum, hupp]
      _ = ∑ i : Fin P.n, P.delta i := by
              simp
      _ = 1 := by simpa using P.sum_delta

/-- The lower Darboux integral of the Dirichlet function over the unit interval is zero. -/
lemma dirichletFunction_lower_integral :
    lowerDarbouxIntegral Real.dirichlet 0 1 = 0 := by
  classical
  have hsum :
      ∀ P : IntervalPartition 0 1, lowerDarbouxSum Real.dirichlet P = 0 :=
    fun P => (dirichlet_darboux_sums P).1
  have hmem :
      (0 : ℝ) ∈ Set.range (fun P : IntervalPartition 0 1 =>
        lowerDarbouxSum Real.dirichlet P) := by
    refine ⟨unitIntervalPartition, ?_⟩
    simp [hsum]
  have hnonempty :
      (Set.range (fun P : IntervalPartition 0 1 =>
        lowerDarbouxSum Real.dirichlet P)).Nonempty := by
    exact ⟨0, hmem⟩
  have hbounded :
      BddAbove (Set.range (fun P : IntervalPartition 0 1 =>
        lowerDarbouxSum Real.dirichlet P)) := by
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    simp [hsum]
  refine le_antisymm ?_ ?_
  · simp [lowerDarbouxIntegral]
    refine csSup_le hnonempty ?_
    intro y hy
    rcases hy with ⟨P, rfl⟩
    simp [hsum]
  · simp [lowerDarbouxIntegral]
    exact le_csSup hbounded hmem

/-- The upper Darboux integral of the Dirichlet function over the unit interval is one. -/
lemma dirichletFunction_upper_integral :
    upperDarbouxIntegral Real.dirichlet 0 1 = 1 := by
  classical
  have hsum :
      ∀ P : IntervalPartition 0 1, upperDarbouxSum Real.dirichlet P = 1 :=
    fun P => (dirichlet_darboux_sums P).2
  have hmem :
      (1 : ℝ) ∈ Set.range (fun P : IntervalPartition 0 1 =>
        upperDarbouxSum Real.dirichlet P) := by
    refine ⟨unitIntervalPartition, ?_⟩
    simp [hsum]
  have hnonempty :
      (Set.range (fun P : IntervalPartition 0 1 =>
        upperDarbouxSum Real.dirichlet P)).Nonempty := by
    exact ⟨1, hmem⟩
  have hbounded :
      BddBelow (Set.range (fun P : IntervalPartition 0 1 =>
        upperDarbouxSum Real.dirichlet P)) := by
    refine ⟨1, ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    simp [hsum]
  refine le_antisymm ?_ ?_
  · simp [upperDarbouxIntegral]
    exact csInf_le hbounded hmem
  · simp [upperDarbouxIntegral]
    refine le_csInf hnonempty ?_
    intro y hy
    rcases hy with ⟨P, rfl⟩
    simp [hsum]

namespace Real

open BoxIntegral MeasureTheory

/-- The closed hull of a one-dimensional box contains a tag with rational coordinate. -/
private lemma existsRationalPointInIcc (J : Box (Fin 1)) :
    ∃ x : Fin 1 → ℝ, x ∈ Box.Icc J ∧ (x 0) ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨q, hqlower, hqupper⟩ := exists_rat_btwn (J.lower_lt_upper 0)
  refine ⟨fun _ ↦ q, ?_, ⟨q, rfl⟩⟩
  refine ⟨?_, ?_⟩ <;> intro i <;> fin_cases i
  · exact hqlower.le
  · exact hqupper.le

/-- The closed hull of a one-dimensional box contains a tag with irrational coordinate. -/
private lemma existsIrrationalPointInIcc (J : Box (Fin 1)) :
    ∃ x : Fin 1 → ℝ, x ∈ Box.Icc J ∧ Irrational (x 0) := by
  obtain ⟨x, hxirr, hqlower, hqupper⟩ := exists_irrational_btwn (J.lower_lt_upper 0)
  refine ⟨fun _ ↦ x, ?_, hxirr⟩
  refine ⟨?_, ?_⟩ <;> intro i <;> fin_cases i
  · exact hqlower.le
  · exact hqupper.le

/-- The Dirichlet integral sum on a partition of the unit box with rational tags is one. -/
private lemma integralSum_dirichlet_eq_one_of_rationalTags
    (partition : TaggedPrepartition (Box.ofRealInterval 0 1 zero_lt_one)) (hπp : partition.IsPartition)
    (hRat : ∀ J ∈ partition, (partition.tag J 0) ∈ Set.range ((↑) : ℚ → ℝ)) :
    integralSum (fun x ↦ dirichlet (x 0)) volume.toBoxAdditive.toSMul partition = 1 := by
  -- Each summand equals the volume of its box.
  calc
    integralSum (fun x ↦ dirichlet (x 0)) volume.toBoxAdditive.toSMul partition =
        ∑ J ∈ partition.toPrepartition.boxes, (volume : Measure (Fin 1 → ℝ)).toBoxAdditive J := by
      unfold integralSum
      refine Finset.sum_congr rfl ?_
      intro J hJ
      dsimp only
      rw [dirichlet_value_rational (hRat J hJ), BoxAdditiveMap.toSMul_apply, smul_eq_mul,
        mul_one]
    _ = (volume : Measure (Fin 1 → ℝ)).toBoxAdditive (Box.ofRealInterval 0 1 zero_lt_one) :=
      BoxAdditiveMap.sum_partition_boxes
        (volume : Measure (Fin 1 → ℝ)).toBoxAdditive le_top hπp
    _ = 1 := by
      rw [Box.volume_apply, Fin.prod_univ_one, Box.ofRealInterval_upper,
        Box.ofRealInterval_lower, sub_zero]

/-- The Dirichlet integral sum on a prepartition of the unit box with irrational tags is zero. -/
private lemma integralSum_dirichlet_eq_zero_of_irrationalTags
    (partition : TaggedPrepartition (Box.ofRealInterval 0 1 zero_lt_one))
    (hIrr : ∀ J ∈ partition, Irrational (partition.tag J 0)) :
    integralSum (fun x ↦ dirichlet (x 0)) volume.toBoxAdditive.toSMul partition = 0 := by
  unfold integralSum
  refine Finset.sum_eq_zero ?_
  intro J hJ
  dsimp only
  rw [dirichlet_value_irrational (hIrr J hJ), map_zero]

/-- The Dirichlet function on the unit interval fails tagged-box Riemann integrability.
Rational and irrational tags give sums one and zero on the same sufficiently fine partition. -/
theorem not_riemannIntegrableOnUnitInterval_dirichlet :
    ¬ RiemannIntegrableOnUnitInterval dirichlet := by
  intro hf
  classical
  let I := Box.ofRealInterval 0 1 zero_lt_one
  let ε : ℝ := 1 / 4
  have hε : 0 < ε := by norm_num [ε]
  let r : ℝ := hf.convergenceR ε I.distortion 0
  have hr : 0 < r := (hf.convergenceR ε I.distortion 0).2
  have hr2 : 0 < r / 2 := half_pos hr
  let rhalf : (Fin 1 → ℝ) → Set.Ioi (0 : ℝ) := fun _ ↦ ⟨r / 2, hr2⟩
  obtain ⟨partition, hπhalf, hπp⟩ :=
    IntegrationParams.exists_memBaseSet_isPartition IntegrationParams.Riemann I le_rfl rhalf
  have hconst : ∀ x : Fin 1 → ℝ,
      hf.convergenceR ε I.distortion x = hf.convergenceR ε I.distortion 0 :=
    hf.convergenceR_cond ε I.distortion rfl
  choose rationalTag hRationalTag_mem hRationalTag using existsRationalPointInIcc
  choose irrationalTag hIrrationalTag_mem hIrrationalTag using existsIrrationalPointInIcc
  let πq := partition.retag rationalTag hRationalTag_mem
  let πi := partition.retag irrationalTag hIrrationalTag_mem
  have hretag (τ : Box (Fin 1) → Fin 1 → ℝ) (hτ : ∀ J, τ J ∈ Box.Icc J) :
      IntegrationParams.Riemann.MemBaseSet I I.distortion (hf.convergenceR ε I.distortion)
        (partition.retag τ hτ) := by
    refine IntegrationParams.MemBaseSet.mono I le_rfl le_rfl ?_
      (partition.retag_memBaseSet_riemann hr hr2 hπhalf τ hτ)
    intro x _
    rw [hconst x]
  have hπq_partition : πq.IsPartition := by
    simpa only [πq, TaggedPrepartition.IsPartition, TaggedPrepartition.retag_toPrepartition]
      using hπp
  have hπq_rational : ∀ J ∈ πq, (πq.tag J 0) ∈ Set.range ((↑) : ℚ → ℝ) := by
    intro J hJ
    rw [← TaggedPrepartition.mem_toPrepartition, TaggedPrepartition.retag_toPrepartition] at hJ
    rw [partition.retag_tag_of_mem rationalTag hRationalTag_mem hJ]
    exact hRationalTag J
  have hπi_irrational : ∀ J ∈ πi, Irrational (πi.tag J 0) := by
    intro J hJ
    rw [← TaggedPrepartition.mem_toPrepartition, TaggedPrepartition.retag_toPrepartition] at hJ
    rw [partition.retag_tag_of_mem irrationalTag hIrrationalTag_mem hJ]
    exact hIrrationalTag J
  have hsum_q := integralSum_dirichlet_eq_one_of_rationalTags πq hπq_partition hπq_rational
  have hsum_i := integralSum_dirichlet_eq_zero_of_irrationalTags πi hπi_irrational
  have hUnion : πq.iUnion = πi.iUnion := by
    simp only [πq, πi, TaggedPrepartition.iUnion, TaggedPrepartition.retag_toPrepartition]
  have hdist := hf.dist_integralSum_le_of_memBaseSet hε hε
    (hretag rationalTag hRationalTag_mem) (hretag irrationalTag hIrrationalTag_mem) hUnion
  change dist (integralSum (fun x ↦ dirichlet (x 0)) volume.toBoxAdditive.toSMul πq)
    (integralSum (fun x ↦ dirichlet (x 0)) volume.toBoxAdditive.toSMul πi) ≤ ε + ε at hdist
  rw [hsum_q, hsum_i] at hdist
  norm_num [Real.dist_eq, ε] at hdist

end Real

section

open Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

namespace Real

/-- The Dirichlet function is not Darboux Riemann integrable on the unit interval. -/
theorem not_riemannIntegrableOn_dirichlet_zero_one :
    ¬ RiemannIntegrableOn dirichlet 0 1 := by
  intro h
  exact zero_ne_one (dirichletFunction_lower_integral.symm.trans
    (h.2.trans dirichletFunction_upper_integral))

end Real

end

end
