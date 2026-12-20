/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.OneVariable.Darboux

/-!
# Darboux sums for a step function

`stepFunctionExample` equals one below one, one half at one, and zero
above one. On `[0, 2]` the partition with points `0, 1 - ε, 1 + ε, 2`
gives lower and upper Darboux sums `1 - ε` and `1 + ε` for `0 < ε < 1`.
Taking arbitrarily small `ε` proves Riemann integrability with integral one.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 5.1.
-/

@[expose] public section

open scoped BigOperators

/-- The step function with value one below one, one half at one, and zero above one. -/
noncomputable def stepFunctionExample (x : ℝ) : ℝ :=
  if x < 1 then 1 else if x = 1 then (1 : ℝ) / 2 else 0

/-- The midpoint-valued step function takes values in the closed unit interval. -/
lemma stepFunctionExample_bounds (x : ℝ) :
    0 ≤ stepFunctionExample x ∧ stepFunctionExample x ≤ 1 := by
  by_cases hx1 : x < 1
  · simp [stepFunctionExample, hx1]
  · by_cases hx2 : x = 1
    · have h1 : (0 : ℝ) ≤ (1 : ℝ) / 2 := by nlinarith
      have h2 : (1 : ℝ) / 2 ≤ 1 := by nlinarith
      simpa [stepFunctionExample, hx2] using And.intro h1 h2
    · simp [stepFunctionExample, hx1, hx2]

/-- The partition of the interval from zero to two with points zero, one minus ε, one plus ε, and two. -/
noncomputable def stepPartition (ε : ℝ) (hε : 0 < ε ∧ ε < 1) : IntervalPartition 0 2 :=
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

/-- The lower and upper sums of the midpoint-valued step function on its symmetric partition are one minus ε and one plus ε. -/
lemma stepPartition_sums {ε : ℝ} (hε : 0 < ε ∧ ε < 1) :
    lowerDarbouxSum stepFunctionExample (stepPartition ε hε) = 1 - ε ∧
      upperDarbouxSum stepFunctionExample (stepPartition ε hε) = 1 + ε := by
  classical
  let P := stepPartition ε hε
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
  have hlow0 : lowerTag stepFunctionExample P ⟨0, by change 0 < 3; decide⟩ = 1 := by
    have hle : lowerTag stepFunctionExample P ⟨0, by change 0 < 3; decide⟩ ≤ 1 := by
      have : sInf (stepFunctionExample '' I0) ≤ 1 := by
        exact csInf_le (hbelow I0) hleft_mem
      simpa [lowerTag, I0] using! this
    have hge : 1 ≤ lowerTag stepFunctionExample P ⟨0, by change 0 < 3; decide⟩ := by
      have : 1 ≤ sInf (stepFunctionExample '' I0) := by
        refine le_csInf hleft_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        simp [hleft_const x hx]
      simpa [lowerTag, I0] using! this
    exact le_antisymm hle hge
  have hupp0 : upperTag stepFunctionExample P ⟨0, by change 0 < 3; decide⟩ = 1 := by
    have hge : 1 ≤ upperTag stepFunctionExample P ⟨0, by change 0 < 3; decide⟩ := by
      have : 1 ≤ sSup (stepFunctionExample '' I0) := by
        exact le_csSup (habove I0) hleft_mem
      simpa [upperTag, I0] using! this
    have hle : upperTag stepFunctionExample P ⟨0, by change 0 < 3; decide⟩ ≤ 1 := by
      have : sSup (stepFunctionExample '' I0) ≤ 1 := by
        refine csSup_le hleft_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact (stepFunctionExample_bounds x).2
      simpa [upperTag, I0] using! this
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
  have hlow1 : lowerTag stepFunctionExample P ⟨1, by change 1 < 3; decide⟩ = 0 := by
    have hle : lowerTag stepFunctionExample P ⟨1, by change 1 < 3; decide⟩ ≤ 0 := by
      have : sInf (stepFunctionExample '' I1) ≤ 0 := by
        exact csInf_le (hbelow I1) hmid_mem0
      simpa [lowerTag, I1] using! this
    have hge : 0 ≤ lowerTag stepFunctionExample P ⟨1, by change 1 < 3; decide⟩ := by
      have : 0 ≤ sInf (stepFunctionExample '' I1) := by
        refine le_csInf hmid_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact (stepFunctionExample_bounds x).1
      simpa [lowerTag, I1] using! this
    exact le_antisymm hle hge
  have hupp1 : upperTag stepFunctionExample P ⟨1, by change 1 < 3; decide⟩ = 1 := by
    have hge : 1 ≤ upperTag stepFunctionExample P ⟨1, by change 1 < 3; decide⟩ := by
      have : 1 ≤ sSup (stepFunctionExample '' I1) := by
        exact le_csSup (habove I1) hmid_mem1
      simpa [upperTag, I1] using! this
    have hle : upperTag stepFunctionExample P ⟨1, by change 1 < 3; decide⟩ ≤ 1 := by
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
  have hlow2 : lowerTag stepFunctionExample P ⟨2, by change 2 < 3; decide⟩ = 0 := by
    have hle : lowerTag stepFunctionExample P ⟨2, by change 2 < 3; decide⟩ ≤ 0 := by
      have : sInf (stepFunctionExample '' I2) ≤ 0 := by
        exact csInf_le (hbelow I2) hright_mem
      simpa [lowerTag, I2] using! this
    have hge : 0 ≤ lowerTag stepFunctionExample P ⟨2, by change 2 < 3; decide⟩ := by
      have : 0 ≤ sInf (stepFunctionExample '' I2) := by
        refine le_csInf hright_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact (stepFunctionExample_bounds x).1
      simpa [lowerTag, I2] using! this
    exact le_antisymm hle hge
  have hupp2 : upperTag stepFunctionExample P ⟨2, by change 2 < 3; decide⟩ = 0 := by
    have hge : 0 ≤ upperTag stepFunctionExample P ⟨2, by change 2 < 3; decide⟩ := by
      have : 0 ≤ sSup (stepFunctionExample '' I2) := by
        exact le_csSup (habove I2) hright_mem
      simpa [upperTag, I2] using! this
    have hle : upperTag stepFunctionExample P ⟨2, by change 2 < 3; decide⟩ ≤ 0 := by
      have : sSup (stepFunctionExample '' I2) ≤ 0 := by
        refine csSup_le hright_nonempty ?_
        intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        simp [hright_const x hx]
      simpa [upperTag, I2] using! this
    exact le_antisymm hle hge
  have hdelta0 : P.delta ⟨0, by change 0 < 3; decide⟩ = 1 - ε := by
    change P.points 1 - P.points 0 = 1 - ε
    rw [hP0, hP1]
    ring
  have hdelta1 : P.delta ⟨1, by change 1 < 3; decide⟩ = 2 * ε := by
    change P.points 2 - P.points 1 = 2 * ε
    rw [hP1, hP2]
    ring
  have hdelta2 : P.delta ⟨2, by change 2 < 3; decide⟩ = 1 - ε := by
    change P.points 3 - P.points 2 = 1 - ε
    rw [hP2, hP3]
    ring
  have hlow_sum : lowerDarbouxSum stepFunctionExample P = 1 - ε := by
    calc
      lowerDarbouxSum stepFunctionExample P
          = lowerTag stepFunctionExample P ⟨0, by change 0 < 3; decide⟩ * P.delta ⟨0, by change 0 < 3; decide⟩ +
              lowerTag stepFunctionExample P ⟨1, by change 1 < 3; decide⟩ * P.delta ⟨1, by change 1 < 3; decide⟩ +
              lowerTag stepFunctionExample P ⟨2, by change 2 < 3; decide⟩ * P.delta ⟨2, by change 2 < 3; decide⟩ := by
                dsimp [lowerDarbouxSum, P, stepPartition]
                rw [Fin.sum_univ_three]
      _ = 1 * (1 - ε) + 0 * (2 * ε) + 0 * (1 - ε) := by
            simp [hlow0, hlow1, hlow2, hdelta0, hdelta1, hdelta2]
      _ = 1 - ε := by ring
  have hupp_sum : upperDarbouxSum stepFunctionExample P = 1 + ε := by
    calc
      upperDarbouxSum stepFunctionExample P
          = upperTag stepFunctionExample P ⟨0, by change 0 < 3; decide⟩ * P.delta ⟨0, by change 0 < 3; decide⟩ +
              upperTag stepFunctionExample P ⟨1, by change 1 < 3; decide⟩ * P.delta ⟨1, by change 1 < 3; decide⟩ +
              upperTag stepFunctionExample P ⟨2, by change 2 < 3; decide⟩ * P.delta ⟨2, by change 2 < 3; decide⟩ := by
                dsimp [upperDarbouxSum, P, stepPartition]
                rw [Fin.sum_univ_three]
      _ = 1 * (1 - ε) + 1 * (2 * ε) + 0 * (1 - ε) := by
            simp [hupp0, hupp1, hupp2, hdelta0, hdelta1, hdelta2]
      _ = 1 + ε := by ring
  exact ⟨by simpa [P] using hlow_sum, by simpa [P] using hupp_sum⟩

/-- The midpoint-valued step function is Riemann integrable from zero to two with integral one. -/
lemma stepFunctionExample_riemannIntegral :
    ∃ hf : RiemannIntegrableOn stepFunctionExample 0 2,
      riemannIntegral stepFunctionExample 0 2 hf = 1 := by
  classical
  have hmin : ∀ x ∈ Set.Icc 0 2, 0 ≤ stepFunctionExample x := by
    intro x hx
    exact (stepFunctionExample_bounds x).1
  have hmax : ∀ x ∈ Set.Icc 0 2, stepFunctionExample x ≤ 1 := by
    intro x hx
    exact (stepFunctionExample_bounds x).2
  have hbounded : ∃ M : ℝ, ∀ x ∈ Set.Icc 0 2, |stepFunctionExample x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x hx
    have h := stepFunctionExample_bounds x
    have hnonneg : 0 ≤ stepFunctionExample x := h.1
    have hle : stepFunctionExample x ≤ 1 := h.2
    simpa [abs_of_nonneg hnonneg] using hle
  have hbounds :=
    lower_upper_integral_bounds (f := stepFunctionExample) (a := 0) (b := 2)
      (m := 0) (M := 1) (hab := by linarith) hmin hmax
  have hBddAbove :
      BddAbove (Set.range (fun P : IntervalPartition 0 2 =>
        lowerDarbouxSum stepFunctionExample P)) := by
    refine ⟨1 * (2 - 0), ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have hsum :=
      lower_upper_sum_bounds (f := stepFunctionExample) (a := 0) (b := 2)
        (m := 0) (M := 1) hmin hmax P
    exact le_trans hsum.2.1 hsum.2.2
  have hBddBelow :
      BddBelow (Set.range (fun P : IntervalPartition 0 2 =>
        upperDarbouxSum stepFunctionExample P)) := by
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨P, rfl⟩
    have hsum :=
      lower_upper_sum_bounds (f := stepFunctionExample) (a := 0) (b := 2)
        (m := 0) (M := 1) hmin hmax P
    simpa using (le_trans hsum.1 hsum.2.1)
  have hlower_bound :
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        1 - ε ≤ lowerDarbouxIntegral stepFunctionExample 0 2 := by
    intro ε hεpos hεlt
    have hsum := stepPartition_sums (ε := ε) (hε := ⟨hεpos, hεlt⟩)
    have hmem :
        lowerDarbouxSum stepFunctionExample (stepPartition ε ⟨hεpos, hεlt⟩) ∈
          Set.range (fun P : IntervalPartition 0 2 =>
            lowerDarbouxSum stepFunctionExample P) := by
      exact ⟨stepPartition ε ⟨hεpos, hεlt⟩, rfl⟩
    have hsup :
        lowerDarbouxSum stepFunctionExample (stepPartition ε ⟨hεpos, hεlt⟩) ≤
          lowerDarbouxIntegral stepFunctionExample 0 2 := by
      have hsup' :
          lowerDarbouxSum stepFunctionExample (stepPartition ε ⟨hεpos, hεlt⟩) ≤
            sSup (Set.range (fun P : IntervalPartition 0 2 =>
              lowerDarbouxSum stepFunctionExample P)) := by
        exact le_csSup hBddAbove hmem
      simpa [lowerDarbouxIntegral] using hsup'
    simpa [hsum.1] using hsup
  have hupper_bound :
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        upperDarbouxIntegral stepFunctionExample 0 2 ≤ 1 + ε := by
    intro ε hεpos hεlt
    have hsum := stepPartition_sums (ε := ε) (hε := ⟨hεpos, hεlt⟩)
    have hmem :
        upperDarbouxSum stepFunctionExample (stepPartition ε ⟨hεpos, hεlt⟩) ∈
          Set.range (fun P : IntervalPartition 0 2 =>
            upperDarbouxSum stepFunctionExample P) := by
      exact ⟨stepPartition ε ⟨hεpos, hεlt⟩, rfl⟩
    have hinf :
        upperDarbouxIntegral stepFunctionExample 0 2 ≤
          upperDarbouxSum stepFunctionExample (stepPartition ε ⟨hεpos, hεlt⟩) := by
      have hinf' :
          sInf (Set.range (fun P : IntervalPartition 0 2 =>
            upperDarbouxSum stepFunctionExample P)) ≤
              upperDarbouxSum stepFunctionExample (stepPartition ε ⟨hεpos, hεlt⟩) := by
        exact csInf_le hBddBelow hmem
      simpa [upperDarbouxIntegral] using hinf'
    simpa [hsum.2] using hinf
  have hlower_ge : 1 ≤ lowerDarbouxIntegral stepFunctionExample 0 2 := by
    by_contra hlt
    have hLlt : lowerDarbouxIntegral stepFunctionExample 0 2 < 1 := lt_of_not_ge hlt
    have hLnonneg : 0 ≤ lowerDarbouxIntegral stepFunctionExample 0 2 := by
      simpa using hbounds.1
    set ε := (1 - lowerDarbouxIntegral stepFunctionExample 0 2) / 2
    have hεpos : 0 < ε := by
      have : 0 < (1 - lowerDarbouxIntegral stepFunctionExample 0 2) / 2 := by
        linarith [hLlt]
      simpa [ε] using this
    have hεlt : ε < 1 := by
      have : (1 - lowerDarbouxIntegral stepFunctionExample 0 2) / 2 < 1 := by
        linarith [hLnonneg]
      simpa [ε] using this
    have hbound := hlower_bound ε hεpos hεlt
    have hbound' : 1 - (1 - lowerDarbouxIntegral stepFunctionExample 0 2) / 2 ≤
        lowerDarbouxIntegral stepFunctionExample 0 2 := by
      simpa [ε] using hbound
    linarith [hbound', hLlt]
  have hupper_le : upperDarbouxIntegral stepFunctionExample 0 2 ≤ 1 := by
    by_contra hgt
    have hUgt : 1 < upperDarbouxIntegral stepFunctionExample 0 2 := lt_of_not_ge hgt
    have hUle : upperDarbouxIntegral stepFunctionExample 0 2 ≤ 2 := by
      have : upperDarbouxIntegral stepFunctionExample 0 2 ≤ 1 * (2 - 0) := hbounds.2.2
      simpa using this
    set ε := (upperDarbouxIntegral stepFunctionExample 0 2 - 1) / 2
    have hεpos : 0 < ε := by
      have : 0 < (upperDarbouxIntegral stepFunctionExample 0 2 - 1) / 2 := by
        linarith [hUgt]
      simpa [ε] using this
    have hεlt : ε < 1 := by
      have : (upperDarbouxIntegral stepFunctionExample 0 2 - 1) / 2 < 1 := by
        linarith [hUle]
      simpa [ε] using this
    have hbound := hupper_bound ε hεpos hεlt
    have hbound' : upperDarbouxIntegral stepFunctionExample 0 2 ≤
        1 + (upperDarbouxIntegral stepFunctionExample 0 2 - 1) / 2 := by
      simpa [ε] using hbound
    linarith [hbound', hUgt]
  have hmid : lowerDarbouxIntegral stepFunctionExample 0 2 ≤
      upperDarbouxIntegral stepFunctionExample 0 2 := by
    exact hbounds.2.1
  have hlower_eq : lowerDarbouxIntegral stepFunctionExample 0 2 = 1 := by
    apply le_antisymm
    · exact le_trans hmid hupper_le
    · exact hlower_ge
  have hupper_eq : upperDarbouxIntegral stepFunctionExample 0 2 = 1 := by
    apply le_antisymm hupper_le
    exact le_trans hlower_ge hmid
  refine ⟨?hf, ?hIntegral⟩
  · refine ⟨hbounded, ?_⟩
    exact hlower_eq.trans hupper_eq.symm
  · simp [riemannIntegral, hlower_eq]

/-- The step function is computed by comparison with one, taking the midpoint value at one. -/
lemma stepFunctionExample_apply (x : ℝ) :
    stepFunctionExample x = if x < 1 then 1 else if x = 1 then (1 : ℝ) / 2 else 0 := rfl

/-- The symmetric step partition has three subintervals. -/
@[simp] lemma stepPartition_n (ε : ℝ) (hε : 0 < ε ∧ ε < 1) :
    (stepPartition ε hε).n = 3 := rfl

/-- The symmetric step partition has points zero, one minus ε, one plus ε, and two. -/
lemma stepPartition_points (ε : ℝ) (hε : 0 < ε ∧ ε < 1) :
    (stepPartition ε hε).points = ![0, 1 - ε, 1 + ε, 2] := rfl

