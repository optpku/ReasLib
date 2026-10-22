module

public import ReasLib.Analysis.OneVariable.Darboux

public import Mathlib.Topology.Instances.Irrational
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.NormNum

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

/-- The Dirichlet function is the indicator of the rational subset of the real numbers. -/
@[simp] lemma Real.dirichlet_apply (x : ℝ) :
    Real.dirichlet x = (by
      classical
      exact if x ∈ realRationals then 1 else 0) := by
  classical
  rfl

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
