import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap05.section02_part1
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.MergeRecovery.Chap02.section03
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.MergeRecovery.Chap03.section03
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.MergeRecovery.Chap05.section01
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Set.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Analysis.OneVariable.Darboux
import ReasLib.MergeRecovery.PrivateAccess

open scoped BigOperators

section

section Chap05
section Section02

/- A three-point partition of `[a, c]` with an interior point `b`. -/
lemma source0_intervalPartition_append {a b c : ℝ} {f : ℝ → ℝ}
    (P1 : IntervalPartition a b) (P2 : IntervalPartition b c) :
    ∃ P : IntervalPartition a c, b ∈ Set.range P.points ∧
      lowerDarbouxSum f P = lowerDarbouxSum f P1 + lowerDarbouxSum f P2 ∧
      upperDarbouxSum f P = upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
  classical
  let n1 : ℕ := P1.n
  let n2 : ℕ := P2.n
  let points : Fin (n1 + n2 + 1) → ℝ := fun i =>
    if h : (i : ℕ) ≤ n1 then
      P1.points ⟨i, Nat.lt_succ_of_le h⟩
    else
      P2.points ⟨i - n1, by
        have hi' : n1 < i.val := Nat.lt_of_not_ge h
        have hi'' : i.val ≤ n1 + n2 := Nat.le_of_lt_succ i.isLt
        have hi : i.val - n1 ≤ n2 := by
          omega
        exact Nat.lt_succ_of_le hi⟩
  have hmono : StrictMono points := by
    refine (Fin.strictMono_iff_lt_succ (f := points)).2 ?_
    intro i
    by_cases hlt : (i : ℕ) < n1
    · have hi_le : (i : ℕ) ≤ n1 := le_of_lt hlt
      have hisucc_le : (i.succ : ℕ) ≤ n1 := Nat.succ_le_of_lt hlt
      have hisucc_le' : (i : ℕ) + 1 ≤ n1 := by
        simpa using hisucc_le
      have hidx :
          (⟨i.val, Nat.lt_succ_of_le hi_le⟩ : Fin (n1 + 1)) <
            ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ :=
        (Fin.lt_def).2 (Nat.lt_succ_self i.val)
      have hleft : points i.castSucc = P1.points ⟨i.val, Nat.lt_succ_of_le hi_le⟩ := by
        simp [points, hi_le]
      have hright : points i.succ = P1.points ⟨i.val + 1, Nat.succ_lt_succ hlt⟩ := by
        simp [points, hisucc_le']
      simpa [hleft, hright] using P1.mono hidx
    · have hge : n1 ≤ (i : ℕ) := le_of_not_gt hlt
      by_cases hEq : (i : ℕ) = n1
      · have hsucc_not_le : ¬ (i.succ : ℕ) ≤ n1 := by
          exact not_le_of_gt (by simp [hEq])
        have hpos : (i.succ : ℕ) - n1 = 1 := by
          simp [hEq]
        have hlt' : n1 < n1 + n2 := by
          simpa [hEq] using i.isLt
        have hposn2 : 0 < n2 := by
          omega
        have h1 : (1 : ℕ) ≤ n2 := Nat.succ_le_iff.mpr hposn2
        have hmono2' := (Fin.strictMono_iff_lt_succ (f := P2.points)).1 P2.mono
        have hmono2 : P2.points 0 < P2.points ⟨1, Nat.lt_succ_of_le h1⟩ := by
          simpa using hmono2' ⟨0, hposn2⟩
        have hleft2 : P2.points 0 = b := P2.left_eq
        have hright2 :
            points i.succ = P2.points ⟨1, by
              exact Nat.lt_succ_of_le h1⟩ := by
          have hsucc_not_le' : ¬ (i : ℕ) + 1 ≤ n1 := by
            simpa using hsucc_not_le
          have hpos' : (i : ℕ) + 1 - n1 = 1 := by
            simpa using hpos
          simp [points, hsucc_not_le', hpos']
        have hleft1 : points i.castSucc = b := by
          have hi_le' : (i : ℕ) ≤ n1 := by
            simp [hEq]
          have hpoints : points i.castSucc = P1.points ⟨n1, Nat.lt_succ_self n1⟩ := by
            simp [points, hEq]
          simpa [hpoints] using P1.right_eq
        have hgt : points i.castSucc < points i.succ := by
          simpa [hleft1, hleft2, hright2] using hmono2
        simpa using hgt
      · have hgt : n1 < (i : ℕ) := lt_of_le_of_ne hge (Ne.symm hEq)
        have hnot_le : ¬ (i : ℕ) ≤ n1 := not_le_of_gt hgt
        have hsucc_not_le : ¬ (i.succ : ℕ) ≤ n1 := by
          exact not_le_of_gt (lt_trans hgt (Nat.lt_succ_self i.val))
        have hsucc_not_le' : ¬ (i : ℕ) + 1 ≤ n1 := by
          simpa using hsucc_not_le
        have hidx :
            (⟨i.val - n1, by
              have h1 : i.val - n1 ≤ n2 := by omega
              exact Nat.lt_succ_of_le h1⟩ : Fin (n2 + 1)) <
              ⟨i.val + 1 - n1, by
                have h1 : i.val + 1 - n1 ≤ n2 := by omega
                exact Nat.lt_succ_of_le h1⟩ :=
          by
            have hlt' : i.val - n1 < i.val + 1 - n1 := by
              apply Nat.sub_lt_sub_right (c := n1) (a := i.val) (b := i.val + 1)
              · exact le_of_lt hgt
              · exact Nat.lt_succ_self i.val
            exact (Fin.lt_def).2 hlt'
        have hgt' : points i.castSucc < points i.succ := by
          have hmono2 := P2.mono hidx
          simpa [points, hnot_le, hsucc_not_le'] using hmono2
        simpa using hgt'
  have hleft : points 0 = a := by
    have h0 : (0 : ℕ) ≤ n1 := Nat.zero_le n1
    simp [points, h0, P1.left_eq]
  have hright : points ⟨n1 + n2, Nat.lt_succ_self _⟩ = c := by
    by_cases h2 : n2 = 0
    · have hbc' : b = c := by
        have hright' : P2.points 0 = c := by simpa [n2, h2] using P2.right_eq
        calc
          b = P2.points 0 := by simpa using P2.left_eq.symm
          _ = c := hright'
      have hle : (n1 + n2 : ℕ) ≤ n1 := by simp [h2]
      have hpoints : points ⟨n1 + n2, Nat.lt_succ_self _⟩ =
          P1.points ⟨n1, Nat.lt_succ_self n1⟩ := by
        simp [points, h2]
      calc
        points ⟨n1 + n2, Nat.lt_succ_self _⟩ = P1.points ⟨n1, by
            exact Nat.lt_succ_self n1⟩ := hpoints
        _ = b := P1.right_eq
        _ = c := hbc'
    · have hnot_le : ¬ (n1 + n2 : ℕ) ≤ n1 := by
        have hpos : 0 < n2 := Nat.pos_of_ne_zero h2
        exact not_le_of_gt (Nat.lt_add_of_pos_right (n := n1) hpos)
      have hsub : (n1 + n2 : ℕ) - n1 = n2 := by
        exact Nat.add_sub_cancel_left n1 n2
      have hpoints : points ⟨n1 + n2, Nat.lt_succ_self _⟩ =
          P2.points ⟨n2, Nat.lt_succ_self n2⟩ := by
        simp [points, hnot_le, hsub]
      simpa [hsub] using (Eq.trans hpoints P2.right_eq)
  let P : IntervalPartition a c :=
    { n := n1 + n2
      points := points
      mono := hmono
      left_eq := hleft
      right_eq := hright }
  have hbP : b ∈ Set.range P.points := by
    refine ⟨⟨n1, Nat.lt_succ_of_le (Nat.le_add_right n1 n2)⟩, ?_⟩
    have hle : (n1 : ℕ) ≤ n1 := le_rfl
    have hpoints : points ⟨n1, Nat.lt_succ_of_le (Nat.le_add_right n1 n2)⟩ =
        P1.points ⟨n1, Nat.lt_succ_self n1⟩ := by
      simp [points]
    calc
      P.points ⟨n1, Nat.lt_succ_of_le (Nat.le_add_right n1 n2)⟩ =
          points ⟨n1, Nat.lt_succ_of_le (Nat.le_add_right n1 n2)⟩ := rfl
      _ = P1.points ⟨n1, Nat.lt_succ_self n1⟩ := hpoints
      _ = b := P1.right_eq
  have hcast1 : n1 + 1 ≤ n1 + n2 + 1 :=
    Nat.succ_le_succ (Nat.le_add_right n1 n2)
  have htag1 (i : Fin n1) :
      lowerTag f P1 i = lowerTag f P (Fin.castLE (Nat.le_add_right n1 n2) i) := by
    cases i with
    | mk i hi =>
        have hi_le : i ≤ n1 := le_of_lt hi
        have hisucc_le : i + 1 ≤ n1 := Nat.succ_le_iff.mpr hi
        simp [lowerTag, P, points, hi_le, hisucc_le]
  have hdelta1 (i : Fin n1) :
      P1.delta i = P.delta (Fin.castLE (Nat.le_add_right n1 n2) i) := by
    cases i with
    | mk i hi =>
        have hi_le : i ≤ n1 := le_of_lt hi
        have hisucc_le : i + 1 ≤ n1 := Nat.succ_le_iff.mpr hi
        simp [IntervalPartition.delta, P, points, hi_le, hisucc_le]
  have htag2 (i : Fin n2) :
      lowerTag f P2 i = lowerTag f P ⟨i.val + n1, by
        have hi' : i.val + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
        dsimp [P]
        rw [Nat.add_comm n1 n2]
        exact hi'⟩ := by
    cases i with
    | mk i hi =>
        by_cases hzero : i = 0
        · subst hzero
          have hposn2 : 0 < n2 := by
            simpa using hi
          have hle : (n1 : ℕ) ≤ n1 := le_rfl
          have hnot_le : ¬ ((n1 + 1 : ℕ) ≤ n1) := by
            exact not_le_of_gt (Nat.lt_succ_self n1)
          have hright1 : P1.points ⟨n1, Nat.lt_succ_of_le hle⟩ = b := by
            simpa using P1.right_eq
          simp [lowerTag, P, points, hnot_le, hright1, P2.left_eq]
        · have hgt : ¬ ((i + n1 : ℕ) ≤ n1) := by
            have hi' : 0 < i := Nat.pos_of_ne_zero hzero
            have hlt : n1 < i + n1 := by
              simpa [Nat.add_comm] using (Nat.lt_add_of_pos_right (n := n1) hi')
            exact not_le_of_gt hlt
          have hgt' : ¬ ((i + n1 + 1 : ℕ) ≤ n1) := by
            have hlt' : n1 < i + n1 + 1 := by
              omega
            exact not_le_of_gt hlt'
          have hsub : i + n1 + 1 - n1 = i + 1 := by
            omega
          simp [lowerTag, P, points, hgt, hgt', hsub]
  have hdelta2 (i : Fin n2) :
      P2.delta i = P.delta ⟨i.val + n1, by
        have hi' : i.val + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
        dsimp [P]
        rw [Nat.add_comm n1 n2]
        exact hi'⟩ := by
    cases i with
    | mk i hi =>
        by_cases hzero : i = 0
        · subst hzero
          have hposn2 : 0 < n2 := by
            simpa using hi
          have hle : (n1 : ℕ) ≤ n1 := le_rfl
          have hnot_le : ¬ ((n1 + 1 : ℕ) ≤ n1) := by
            exact not_le_of_gt (Nat.lt_succ_self n1)
          have hright1 : P1.points ⟨n1, Nat.lt_succ_of_le hle⟩ = b := by
            simpa using P1.right_eq
          simp [IntervalPartition.delta, P, points, hnot_le, hright1, P2.left_eq]
        · have hgt : ¬ ((i + n1 : ℕ) ≤ n1) := by
            have hi' : 0 < i := Nat.pos_of_ne_zero hzero
            have hlt : n1 < i + n1 := by
              simpa [Nat.add_comm] using (Nat.lt_add_of_pos_right (n := n1) hi')
            exact not_le_of_gt hlt
          have hgt' : ¬ ((i + n1 + 1 : ℕ) ≤ n1) := by
            have hlt' : n1 < i + n1 + 1 := by
              omega
            exact not_le_of_gt hlt'
          have hsub : i + n1 + 1 - n1 = i + 1 := by
            omega
          simp [IntervalPartition.delta, P, points, hgt, hgt', hsub]
  have htag1_upper (i : Fin n1) :
      upperTag f P1 i = upperTag f P (Fin.castLE (Nat.le_add_right n1 n2) i) := by
    cases i with
    | mk i hi =>
        have hi_le : i ≤ n1 := le_of_lt hi
        have hisucc_le : i + 1 ≤ n1 := Nat.succ_le_iff.mpr hi
        simp [upperTag, P, points, hi_le, hisucc_le]
  have hdelta1_upper (i : Fin n1) :
      P1.delta i = P.delta (Fin.castLE (Nat.le_add_right n1 n2) i) := by
    simpa using hdelta1 i
  have htag2_upper (i : Fin n2) :
      upperTag f P2 i = upperTag f P ⟨i.val + n1, by
        have hi' : i.val + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
        dsimp [P]
        rw [Nat.add_comm n1 n2]
        exact hi'⟩ := by
    cases i with
    | mk i hi =>
        by_cases hzero : i = 0
        · subst hzero
          have hposn2 : 0 < n2 := by
            simpa using hi
          have hle : (n1 : ℕ) ≤ n1 := le_rfl
          have hnot_le : ¬ ((n1 + 1 : ℕ) ≤ n1) := by
            exact not_le_of_gt (Nat.lt_succ_self n1)
          have hright1 : P1.points ⟨n1, Nat.lt_succ_of_le hle⟩ = b := by
            simpa using P1.right_eq
          simp [upperTag, P, points, hnot_le, hright1, P2.left_eq]
        · have hgt : ¬ ((i + n1 : ℕ) ≤ n1) := by
            have hi' : 0 < i := Nat.pos_of_ne_zero hzero
            have hlt : n1 < i + n1 := by
              simpa [Nat.add_comm] using (Nat.lt_add_of_pos_right (n := n1) hi')
            exact not_le_of_gt hlt
          have hgt' : ¬ ((i + n1 + 1 : ℕ) ≤ n1) := by
            have hlt' : n1 < i + n1 + 1 := by
              omega
            exact not_le_of_gt hlt'
          have hsub : i + n1 + 1 - n1 = i + 1 := by
            omega
          simp [upperTag, P, points, hgt, hgt', hsub]
  have hdelta2_upper (i : Fin n2) :
      P2.delta i = P.delta ⟨i.val + n1, by
        have hi' : i.val + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
        dsimp [P]
        rw [Nat.add_comm n1 n2]
        exact hi'⟩ := by
    simpa using hdelta2 i
  have hsum_lower :
      lowerDarbouxSum f P = lowerDarbouxSum f P1 + lowerDarbouxSum f P2 := by
    classical
    let F : ℕ → ℝ := fun i =>
      if h : i < P.n then lowerTag f P ⟨i, h⟩ * P.delta ⟨i, h⟩ else 0
    have hsumP :
        lowerDarbouxSum f P = ∑ i ∈ Finset.range P.n, F i := by
      have hsum' : lowerDarbouxSum f P = ∑ i : Fin P.n, F i := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := i.isLt
        simp [F, hiP]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := P.n))
      exact Eq.trans hsum' hsum
    have hsumP1 :
        lowerDarbouxSum f P1 = ∑ i ∈ Finset.range n1, F i := by
      have hsum' : lowerDarbouxSum f P1 = ∑ i : Fin n1, F i := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := by
          have hi'' : (i : ℕ) < n1 + n2 := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
          simpa [P] using hi''
        have hcast : (Fin.castLE (Nat.le_add_right n1 n2) i : Fin P.n) = ⟨i, hiP⟩ := by
          rfl
        simp [F, hiP, htag1, hdelta1, hcast]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := n1))
      exact Eq.trans hsum' hsum
    have hsumP2 :
        lowerDarbouxSum f P2 = ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hsum' : lowerDarbouxSum f P2 = ∑ i : Fin n2, F (i + n1) := by
        unfold lowerDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) + n1 < P.n := by
          have hi'' : (i : ℕ) + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
          simpa [Nat.add_comm, P] using hi''
        have htag2' :
            lowerTag f P2 i = lowerTag f P ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (htag2 i)
        have hdelta2' :
            P2.delta i = P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (hdelta2 i)
        have hF : F ((i : ℕ) + n1) =
            lowerTag f P ⟨(i : ℕ) + n1, hiP⟩ * P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simp [F, hiP]
        simp [hF, htag2', hdelta2']
      have hsum := (Fin.sum_univ_eq_sum_range (f := fun i => F (i + n1)) (n := n2))
      exact Eq.trans hsum' hsum
    have hsplit :
        (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range P.n, F i := by
      exact Finset.sum_range_add_sum_Ico F (Nat.le_add_right n1 n2)
    have hsplit' :
        ∑ i ∈ Finset.range P.n, F i =
            (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := by
      simpa using hsplit.symm
    have hIco :
        ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hshift :=
        (Finset.sum_Ico_add (f := F) (a := 0) (b := n2) (c := n1))
      have hshift' :
          ∑ x ∈ Finset.Ico n1 P.n, F x =
            ∑ x ∈ Finset.Ico 0 n2, F (n1 + x) := by
        simpa [P, Nat.add_comm] using hshift.symm
      simpa [Nat.add_comm] using hshift'
    calc
      lowerDarbouxSum f P =
          ∑ i ∈ Finset.range P.n, F i := hsumP
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := hsplit'
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.range n2, F (i + n1) := by
            simp [hIco]
      _ =
          lowerDarbouxSum f P1 + lowerDarbouxSum f P2 := by
            simp [hsumP1.symm, hsumP2.symm]
  have hsum_upper :
      upperDarbouxSum f P =
        upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
    classical
    let F : ℕ → ℝ := fun i =>
      if h : i < P.n then upperTag f P ⟨i, h⟩ * P.delta ⟨i, h⟩ else 0
    have hsumP :
        upperDarbouxSum f P = ∑ i ∈ Finset.range P.n, F i := by
      have hsum' : upperDarbouxSum f P = ∑ i : Fin P.n, F i := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := i.isLt
        simp [F, hiP]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := P.n))
      exact Eq.trans hsum' hsum
    have hsumP1 :
        upperDarbouxSum f P1 = ∑ i ∈ Finset.range n1, F i := by
      have hsum' : upperDarbouxSum f P1 = ∑ i : Fin n1, F i := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) < P.n := by
          have hi'' : (i : ℕ) < n1 + n2 := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
          simpa [P] using hi''
        have hcast : (Fin.castLE (Nat.le_add_right n1 n2) i : Fin P.n) = ⟨i, hiP⟩ := by
          rfl
        simp [F, hiP, htag1_upper, hdelta1_upper, hcast]
      have hsum := (Fin.sum_univ_eq_sum_range (f := F) (n := n1))
      exact Eq.trans hsum' hsum
    have hsumP2 :
        upperDarbouxSum f P2 = ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hsum' : upperDarbouxSum f P2 = ∑ i : Fin n2, F (i + n1) := by
        unfold upperDarbouxSum
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hiP : (i : ℕ) + n1 < P.n := by
          have hi'' : (i : ℕ) + n1 < n2 + n1 := Nat.add_lt_add_right i.isLt n1
          simpa [Nat.add_comm, P] using hi''
        have htag2' :
            upperTag f P2 i = upperTag f P ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (htag2_upper i)
        have hdelta2' :
            P2.delta i = P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simpa using (hdelta2_upper i)
        have hF : F ((i : ℕ) + n1) =
            upperTag f P ⟨(i : ℕ) + n1, hiP⟩ * P.delta ⟨(i : ℕ) + n1, hiP⟩ := by
          simp [F, hiP]
        simp [hF, htag2', hdelta2']
      have hsum := (Fin.sum_univ_eq_sum_range (f := fun i => F (i + n1)) (n := n2))
      exact Eq.trans hsum' hsum
    have hsplit :
        (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range P.n, F i := by
      exact Finset.sum_range_add_sum_Ico F (Nat.le_add_right n1 n2)
    have hsplit' :
        ∑ i ∈ Finset.range P.n, F i =
            (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := by
      simpa using hsplit.symm
    have hIco :
        ∑ i ∈ Finset.Ico n1 P.n, F i =
          ∑ i ∈ Finset.range n2, F (i + n1) := by
      have hshift :=
        (Finset.sum_Ico_add (f := F) (a := 0) (b := n2) (c := n1))
      have hshift' :
          ∑ x ∈ Finset.Ico n1 P.n, F x =
            ∑ x ∈ Finset.Ico 0 n2, F (n1 + x) := by
        simpa [P, Nat.add_comm] using hshift.symm
      simpa [Nat.add_comm] using hshift'
    calc
      upperDarbouxSum f P =
          ∑ i ∈ Finset.range P.n, F i := hsumP
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.Ico n1 P.n, F i := hsplit'
      _ =
          (∑ i ∈ Finset.range n1, F i) +
            ∑ i ∈ Finset.range n2, F (i + n1) := by
            simp [hIco]
      _ =
          upperDarbouxSum f P1 + upperDarbouxSum f P2 := by
            simp [hsumP1.symm, hsumP2.symm]
  exact ⟨P, hbP, hsum_lower, hsum_upper⟩

end Section02
end Chap05
