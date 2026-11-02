import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section01
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Cases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Monotonicity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.OneVariable.Darboux
import ReasLib.Analysis.SpecialFunctions.Dirichlet
import ReasLib.Analysis.SpecialFunctions.Inv
import ReasLib.Analysis.SpecialFunctions.Step
import ReasLib.MergeRecovery.PrivateAccess

section

section Chap05
section Section01

open scoped BigOperators

/- Proposition 5.1.2: If `f : [a, b] → ℝ` is bounded with `m ≤ f x ≤ M` on [a, b]`, then for every partition `P` of `[a, b]` we have `m * (b - a) ≤ L(P, f) ≤ U(P, f) ≤ M * (b - a)`. -/
variable {a b : ℝ}

/- Definition 5.1.3: The lower Darboux integral `∫̲_a^b f` is the supremum of
all lower Darboux sums over partitions of `[a, b]`; the upper Darboux integral
`∫̅_a^b f` is the infimum of all upper Darboux sums over partitions of
`[a, b]`. We also write these without an explicit integration variable. -/
noncomputable def source0_dirichletFunction (x : ℝ) : ℝ := by
  classical
  exact if x ∈ realRationals then 1 else 0

/- The Dirichlet function only takes values in `[0, 1]`. -/
lemma source0_dirichletFunction_bounds (x : ℝ) :
    0 ≤ source0_dirichletFunction x ∧ source0_dirichletFunction x ≤ 1 := by
  classical
  by_cases hx : x ∈ realRationals
  · simp [source0_dirichletFunction, hx]
  · simp [source0_dirichletFunction, hx]

lemma dirichlet_subinterval_has_rat_irr (P : IntervalPartition 0 1) (i : Fin P.n) :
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

lemma source0_dirichlet_tags_eq (P : IntervalPartition 0 1) (i : Fin P.n) :
    lowerTag source0_dirichletFunction P i = 0 ∧
      upperTag source0_dirichletFunction P i = 1 := by
  classical
  rcases dirichlet_subinterval_has_rat_irr P i with
    ⟨⟨x1, hx1Icc, hx1rat⟩, ⟨x0, hx0Icc, hx0irr⟩⟩
  have hnonempty :
      (source0_dirichletFunction '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)).Nonempty := by
    refine ⟨dirichletFunction x1, ?_⟩
    exact ⟨x1, hx1Icc, rfl⟩
  have hbelow :
      BddBelow (source0_dirichletFunction '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) := by
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨x, hxIcc, rfl⟩
    exact (source0_dirichletFunction_bounds x).1
  have habove :
      BddAbove (source0_dirichletFunction '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) := by
    refine ⟨1, ?_⟩
    intro y hy
    rcases hy with ⟨x, hxIcc, rfl⟩
    exact (source0_dirichletFunction_bounds x).2
  have hx0mem :
      (0 : ℝ) ∈ source0_dirichletFunction '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ) := by
    refine ⟨x0, hx0Icc, ?_⟩
    simp [source0_dirichletFunction, hx0irr]
  have hlow_le : lowerTag source0_dirichletFunction P i ≤ 0 := by
    have : sInf (source0_dirichletFunction '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) ≤ 0 := by
      exact csInf_le hbelow hx0mem
    simpa [lowerTag] using this
  have hlow_ge : 0 ≤ lowerTag source0_dirichletFunction P i := by
    have : 0 ≤ sInf (source0_dirichletFunction '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) := by
      refine le_csInf hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hxIcc, rfl⟩
      exact (source0_dirichletFunction_bounds x).1
    simpa [lowerTag] using this
  have hlow : lowerTag source0_dirichletFunction P i = 0 := by
    exact le_antisymm hlow_le hlow_ge
  have hx1mem :
      (1 : ℝ) ∈ source0_dirichletFunction '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ) := by
    refine ⟨x1, hx1Icc, ?_⟩
    simp [source0_dirichletFunction, hx1rat]
  have hupp_ge : 1 ≤ upperTag source0_dirichletFunction P i := by
    have : (1 : ℝ) ≤ sSup (source0_dirichletFunction '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) := by
      exact le_csSup habove hx1mem
    simpa [upperTag] using this
  have hupp_le : upperTag source0_dirichletFunction P i ≤ 1 := by
    have : sSup (source0_dirichletFunction '' Set.Icc (P.points (Fin.castSucc i))
        (P.points i.succ)) ≤ 1 := by
      refine csSup_le hnonempty ?_
      intro y hy
      rcases hy with ⟨x, hxIcc, rfl⟩
      exact (source0_dirichletFunction_bounds x).2
    simpa [upperTag] using this
  have hupp : upperTag source0_dirichletFunction P i = 1 := by
    exact le_antisymm hupp_le hupp_ge
  exact ⟨hlow, hupp⟩

lemma source0_dirichlet_darboux_sums (P : IntervalPartition 0 1) :
    lowerDarbouxSum source0_dirichletFunction P = 0 ∧
      upperDarbouxSum source0_dirichletFunction P = 1 := by
  classical
  have hlow : ∀ i : Fin P.n, lowerTag source0_dirichletFunction P i = 0 :=
    fun i => (source0_dirichlet_tags_eq P i).1
  have hupp : ∀ i : Fin P.n, upperTag source0_dirichletFunction P i = 1 :=
    fun i => (source0_dirichlet_tags_eq P i).2
  constructor
  · simp [lowerDarbouxSum, hlow]
  · calc
      upperDarbouxSum source0_dirichletFunction P
          = ∑ i : Fin P.n, 1 * P.delta i := by
              simp [upperDarbouxSum, hupp]
      _ = ∑ i : Fin P.n, P.delta i := by
              simp
      _ = 1 := intervalPartition_sum_delta P

lemma source0_dirichletFunction_lower_integral :
    lowerDarbouxIntegral source0_dirichletFunction 0 1 = 0 := by
  classical
  have hsum :
      ∀ P : IntervalPartition 0 1, lowerDarbouxSum source0_dirichletFunction P = 0 :=
    fun P => (source0_dirichlet_darboux_sums P).1
  have hmem :
      (0 : ℝ) ∈ Set.range (fun P : IntervalPartition 0 1 =>
        lowerDarbouxSum source0_dirichletFunction P) := by
    refine ⟨unitIntervalPartition, ?_⟩
    simp [hsum]
  have hnonempty :
      (Set.range (fun P : IntervalPartition 0 1 =>
        lowerDarbouxSum source0_dirichletFunction P)).Nonempty := by
    exact ⟨0, hmem⟩
  have hbounded :
      BddAbove (Set.range (fun P : IntervalPartition 0 1 =>
        lowerDarbouxSum source0_dirichletFunction P)) := by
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

/- See `dirichletFunction`. The upper Darboux integral over `[0, 1]` is one. -/
lemma source0_dirichletFunction_upper_integral :
    upperDarbouxIntegral source0_dirichletFunction 0 1 = 1 := by
  classical
  have hsum :
      ∀ P : IntervalPartition 0 1, upperDarbouxSum source0_dirichletFunction P = 1 :=
    fun P => (source0_dirichlet_darboux_sums P).2
  have hmem :
      (1 : ℝ) ∈ Set.range (fun P : IntervalPartition 0 1 =>
        upperDarbouxSum source0_dirichletFunction P) := by
    refine ⟨unitIntervalPartition, ?_⟩
    simp [hsum]
  have hnonempty :
      (Set.range (fun P : IntervalPartition 0 1 =>
        upperDarbouxSum source0_dirichletFunction P)).Nonempty := by
    exact ⟨1, hmem⟩
  have hbounded :
      BddBelow (Set.range (fun P : IntervalPartition 0 1 =>
        upperDarbouxSum source0_dirichletFunction P)) := by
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

/- Definition 5.1.6: A partition `P̃` of `[a, b]` is a refinement of a
partition `P` if, viewed as sets of partition points, `P ⊆ P̃`. -/
noncomputable def source0_stepPartition (ε : ℝ) (hε : 0 < ε ∧ ε < 1) : IntervalPartition 0 2 :=
  { n := 3
    points := ![0, 1 - ε, 1 + ε, 2]
    mono := by
      refine Fin.strictMono_iff_lt_succ.2 ?_
      intro i
      fin_cases i
      · have h : (0 : ℝ) < 1 - ε := by linarith [hε.2]
        change (0 : ℝ) < 1 - ε
        exact h
      · have h : (1 - ε : ℝ) < 1 + ε := by linarith [hε.1]
        change (1 - ε : ℝ) < 1 + ε
        exact h
      · have h : (1 + ε : ℝ) < 2 := by linarith [hε.2]
        change (1 + ε : ℝ) < 2
        exact h
    left_eq := by
      rfl
    right_eq := by
      rfl }

lemma source0_stepPartition_sums {ε : ℝ} (hε : 0 < ε ∧ ε < 1) :
    lowerDarbouxSum stepFunctionExample (source0_stepPartition ε hε) = 1 - ε ∧
      upperDarbouxSum stepFunctionExample (source0_stepPartition ε hε) = 1 + ε := by
  classical
  let P := source0_stepPartition ε hε
  haveI : NeZero P.n := by
    refine ⟨?h⟩
    simp [P, source0_stepPartition]
  have hP0 : P.points 0 = 0 := by rfl
  have hP1 : P.points 1 = 1 - ε := by rfl
  have hP2 : P.points 2 = 1 + ε := by rfl
  have hP3 : P.points 3 = 2 := by rfl
  let I0 : Set ℝ := Set.Icc (P.points 0) (P.points 1)
  let I1 : Set ℝ := Set.Icc (P.points 1) (P.points 2)
  let I2 : Set ℝ := Set.Icc (P.points 2) (P.points 3)
  have hbelow : ∀ s : Set ℝ, BddBelow (stepFunctionExample '' s) := by
    intro s
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact (stepFunctionExample_bounds x).1
  have habove : ∀ s : Set ℝ, BddAbove (stepFunctionExample '' s) := by
    intro s
    refine ⟨1, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    exact (stepFunctionExample_bounds x).2
  have hleft_const : ∀ x ∈ I0, stepFunctionExample x = 1 := by
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    have hxle : x ≤ 1 - ε := by
      simpa [hP1] using hx2
    have hxlt : x < 1 := lt_of_le_of_lt hxle (by linarith [hε.2])
    simp [stepFunctionExample, hxlt]
  have h0Icc : (0 : ℝ) ∈ I0 := by
    have h0le : (0 : ℝ) ≤ 1 - ε := by linarith [hε.2]
    refine ⟨?_, ?_⟩
    · simp [hP0]
    · simpa [hP1] using h0le
  have hleft_mem : (1 : ℝ) ∈ stepFunctionExample '' I0 := by
    refine ⟨0, h0Icc, ?_⟩
    have h0lt : (0 : ℝ) < 1 := by linarith
    simp [stepFunctionExample, h0lt]
  have hleft_nonempty : (stepFunctionExample '' I0).Nonempty := by
    exact ⟨1, hleft_mem⟩
  have hlow0 : lowerTag stepFunctionExample P 0 = 1 := by
    have hle : lowerTag stepFunctionExample P 0 ≤ 1 := by
      have : sInf (stepFunctionExample '' I0) ≤ 1 := by
        exact csInf_le (hbelow I0) hleft_mem
      simpa [lowerTag, I0] using this
    have hge : 1 ≤ lowerTag stepFunctionExample P 0 := by
      have : 1 ≤ sInf (stepFunctionExample '' I0) := by
        refine le_csInf hleft_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        simp [hleft_const x hx]
      simpa [lowerTag, I0] using this
    exact le_antisymm hle hge
  have hupp0 : upperTag stepFunctionExample P 0 = 1 := by
    have hge : 1 ≤ upperTag stepFunctionExample P 0 := by
      have : 1 ≤ sSup (stepFunctionExample '' I0) := by
        exact le_csSup (habove I0) hleft_mem
      simpa [upperTag, I0] using this
    have hle : upperTag stepFunctionExample P 0 ≤ 1 := by
      have : sSup (stepFunctionExample '' I0) ≤ 1 := by
        refine csSup_le hleft_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact (stepFunctionExample_bounds x).2
      simpa [upperTag, I0] using this
    exact le_antisymm hle hge
  have hmidIcc1 : (1 - ε / 2 : ℝ) ∈ I1 := by
    have h1 : 1 - ε ≤ (1 - ε / 2 : ℝ) := by linarith [hε.1]
    have h2 : (1 - ε / 2 : ℝ) ≤ 1 + ε := by linarith [hε.1]
    refine ⟨?_, ?_⟩
    · simpa [I1, hP1] using h1
    · simpa [I1, hP2] using h2
  have hmidIcc0 : (1 + ε / 2 : ℝ) ∈ I1 := by
    have h1 : 1 - ε ≤ (1 + ε / 2 : ℝ) := by linarith [hε.1]
    have h2 : (1 + ε / 2 : ℝ) ≤ 1 + ε := by linarith [hε.1]
    refine ⟨?_, ?_⟩
    · simpa [I1, hP1] using h1
    · simpa [I1, hP2] using h2
  have hmid_mem1 : (1 : ℝ) ∈ stepFunctionExample '' I1 := by
    refine ⟨1 - ε / 2, hmidIcc1, ?_⟩
    have hxlt : (1 - ε / 2 : ℝ) < 1 := by linarith [hε.1]
    simp [stepFunctionExample, hxlt]
  have hmid_mem0 : (0 : ℝ) ∈ stepFunctionExample '' I1 := by
    refine ⟨1 + ε / 2, hmidIcc0, ?_⟩
    have hxgt : 1 < (1 + ε / 2 : ℝ) := by linarith [hε.1]
    have hxlt : ¬ (1 + ε / 2 : ℝ) < 1 := by
      exact not_lt.mpr (le_of_lt hxgt)
    have hxne : (1 + ε / 2 : ℝ) ≠ 1 := by
      exact ne_of_gt hxgt
    simp [stepFunctionExample, hxlt, hxne]
  have hmid_nonempty : (stepFunctionExample '' I1).Nonempty := by
    exact ⟨0, hmid_mem0⟩
  have hlow1 : lowerTag stepFunctionExample P 1 = 0 := by
    have hle : lowerTag stepFunctionExample P 1 ≤ 0 := by
      have : sInf (stepFunctionExample '' I1) ≤ 0 := by
        exact csInf_le (hbelow I1) hmid_mem0
      simpa [lowerTag, I1] using! this
    have hge : 0 ≤ lowerTag stepFunctionExample P 1 := by
      have : 0 ≤ sInf (stepFunctionExample '' I1) := by
        refine le_csInf hmid_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact (stepFunctionExample_bounds x).1
      simpa [lowerTag, I1] using! this
    exact le_antisymm hle hge
  have hupp1 : upperTag stepFunctionExample P 1 = 1 := by
    have hge : 1 ≤ upperTag stepFunctionExample P 1 := by
      have : 1 ≤ sSup (stepFunctionExample '' I1) := by
        exact le_csSup (habove I1) hmid_mem1
      simpa [upperTag, I1] using! this
    have hle : upperTag stepFunctionExample P 1 ≤ 1 := by
      have : sSup (stepFunctionExample '' I1) ≤ 1 := by
        refine csSup_le hmid_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact (stepFunctionExample_bounds x).2
      simpa [upperTag, I1] using! this
    exact le_antisymm hle hge
  have hright_const : ∀ x ∈ I2, stepFunctionExample x = 0 := by
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    have hxge : 1 + ε ≤ x := by
      simpa [hP2] using hx1
    have hxgt : 1 < x := by
      have h1 : 1 < 1 + ε := by linarith [hε.1]
      exact lt_of_lt_of_le h1 hxge
    have hxlt : ¬ x < 1 := by
      exact not_lt.mpr (le_of_lt hxgt)
    have hxne : x ≠ 1 := by
      exact ne_of_gt hxgt
    simp [stepFunctionExample, hxlt, hxne]
  have h2Icc : (2 : ℝ) ∈ I2 := by
    have h1le : 1 + ε ≤ (2 : ℝ) := by linarith [hε.2]
    refine ⟨?_, ?_⟩
    · simpa [hP2] using h1le
    · simp [hP3]
  have hright_mem : (0 : ℝ) ∈ stepFunctionExample '' I2 := by
    refine ⟨2, h2Icc, ?_⟩
    have h2gt : 1 < (2 : ℝ) := by linarith
    have h2lt : ¬ (2 : ℝ) < 1 := by
      exact not_lt.mpr (le_of_lt h2gt)
    have h2ne : (2 : ℝ) ≠ 1 := by
      exact ne_of_gt h2gt
    simp [stepFunctionExample, h2lt, h2ne]
  have hright_nonempty : (stepFunctionExample '' I2).Nonempty := by
    exact ⟨0, hright_mem⟩
  have hlow2 : lowerTag stepFunctionExample P 2 = 0 := by
    have hle : lowerTag stepFunctionExample P 2 ≤ 0 := by
      have : sInf (stepFunctionExample '' I2) ≤ 0 := by
        exact csInf_le (hbelow I2) hright_mem
      simpa [lowerTag, I2] using! this
    have hge : 0 ≤ lowerTag stepFunctionExample P 2 := by
      have : 0 ≤ sInf (stepFunctionExample '' I2) := by
        refine le_csInf hright_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact (stepFunctionExample_bounds x).1
      simpa [lowerTag, I2] using! this
    exact le_antisymm hle hge
  have hupp2 : upperTag stepFunctionExample P 2 = 0 := by
    have hge : 0 ≤ upperTag stepFunctionExample P 2 := by
      have : 0 ≤ sSup (stepFunctionExample '' I2) := by
        exact le_csSup (habove I2) hright_mem
      simpa [upperTag, I2] using! this
    have hle : upperTag stepFunctionExample P 2 ≤ 0 := by
      have : sSup (stepFunctionExample '' I2) ≤ 0 := by
        refine csSup_le hright_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        simp [hright_const x hx]
      simpa [upperTag, I2] using! this
    exact le_antisymm hle hge
  have hdelta0 : P.delta 0 = 1 - ε := by
    change P.points 1 - P.points 0 = 1 - ε
    rw [hP0, hP1]
    ring
  have hdelta1 : P.delta 1 = 2 * ε := by
    change P.points 2 - P.points 1 = 2 * ε
    rw [hP1, hP2]
    ring
  have hdelta2 : P.delta 2 = 1 - ε := by
    change P.points 3 - P.points 2 = 1 - ε
    rw [hP2, hP3]
    ring
  have hlow_sum : lowerDarbouxSum stepFunctionExample P = 1 - ε := by
    calc
      lowerDarbouxSum stepFunctionExample P
          = lowerTag stepFunctionExample P 0 * P.delta 0 +
              lowerTag stepFunctionExample P 1 * P.delta 1 +
              lowerTag stepFunctionExample P 2 * P.delta 2 := by
                dsimp [lowerDarbouxSum, P, source0_stepPartition]
                rw [Fin.sum_univ_three]
                rfl
      _ = 1 * (1 - ε) + 0 * (2 * ε) + 0 * (1 - ε) := by
            simp [hlow0, hlow1, hlow2, hdelta0, hdelta1, hdelta2]
      _ = 1 - ε := by ring
  have hupp_sum : upperDarbouxSum stepFunctionExample P = 1 + ε := by
    calc
      upperDarbouxSum stepFunctionExample P
          = upperTag stepFunctionExample P 0 * P.delta 0 +
              upperTag stepFunctionExample P 1 * P.delta 1 +
              upperTag stepFunctionExample P 2 * P.delta 2 := by
                dsimp [upperDarbouxSum, P, source0_stepPartition]
                rw [Fin.sum_univ_three]
                rfl
      _ = 1 * (1 - ε) + 1 * (2 * ε) + 0 * (1 - ε) := by
            simp [hupp0, hupp1, hupp2, hdelta0, hdelta1, hdelta2]
      _ = 1 + ε := by ring
  exact ⟨by simpa [P] using hlow_sum, by simpa [P] using hupp_sum⟩

/- See `stepFunctionExample`. The function is Riemann integrable on `[0, 2]`
and its integral equals `1`. -/
end Section01
end Chap05
