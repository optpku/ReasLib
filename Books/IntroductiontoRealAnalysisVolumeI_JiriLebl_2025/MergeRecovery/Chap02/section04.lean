import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section04
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.MergeRecovery.Chap02.section03
import ReasLib.MergeRecovery.PrivateAccess

section Chap02
section Section04

/- Definition 2.4.1: A real sequence `{xₙ}` is called a *Cauchy sequence* if
for every `ε > 0` there exists `M ∈ ℕ` such that for all `n, k ≥ M` we have
`|x n - x k| < ε`. -/
lemma neg_one_pow_even_odd (m : ℕ) :
    (-1 : ℝ) ^ (2 * m) = 1 ∧ (-1 : ℝ) ^ (2 * m + 1) = -1 := by
  have hneg1sq : (-1 : ℝ) ^ 2 = (1 : ℝ) := by norm_num
  have h_even : (-1 : ℝ) ^ (2 * m) = 1 := by
    simp [pow_mul, hneg1sq]
  have h_odd : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
    calc
      (-1 : ℝ) ^ (2 * m + 1) = (-1 : ℝ) ^ (2 * m) * (-1) := by
        simp [pow_succ]
      _ = -1 := by
        simp [h_even]
  exact ⟨h_even, h_odd⟩

/- The absolute difference of consecutive powers of `-1` is `2`. -/
lemma neg_one_pow_consecutive_abs (m : ℕ) :
    |(-1 : ℝ) ^ (2 * m) - (-1 : ℝ) ^ (2 * m + 1)| = 2 := by
  obtain ⟨h_even, h_odd⟩ := neg_one_pow_even_odd m
  norm_num [h_even, h_odd]

/- Example 2.4.3: The sequence `{ (-1)^n }_{n = 1}^∞` is not Cauchy. -/
lemma cauchySequence_bounded {x : RealSequence} (hx : CauchySequence x) :
    BoundedSequence x := by
  classical
  obtain ⟨M, hM⟩ := hx 1 (by norm_num)
  have htail : ∀ ⦃n⦄, M ≤ n → |x n| ≤ |x M| + 1 := by
    intro n hn
    have hdiff : |x n - x M| < 1 := hM hn le_rfl
    have htriangle : |(x n - x M) + x M| ≤ |x n - x M| + |x M| := by
      simpa using (abs_add_le (x n - x M) (x M))
    have hdiff_le : |x n - x M| ≤ 1 := le_of_lt hdiff
    calc
      |x n| = |(x n - x M) + x M| := by ring_nf
      _ ≤ |x n - x M| + |x M| := htriangle
      _ ≤ |x M| + 1 := by nlinarith
  have hne : (Finset.range (M + 1)).Nonempty := ⟨0, by simp⟩
  let B :=
    max (|x M| + 1) ((Finset.range (M + 1)).sup' hne (fun n => |x n|))
  refine ⟨B, ?_⟩
  intro n
  by_cases hlt : n < M
  · have hn_mem : n ∈ Finset.range (M + 1) := by
      exact Finset.mem_range.mpr (lt_of_lt_of_le hlt (Nat.le_succ _))
    have hprefix :
        |x n| ≤ (Finset.range (M + 1)).sup' hne (fun m => |x m|) :=
      by
        classical
        simpa using
          ((Finset.le_sup' (s := Finset.range (M + 1)) (f := fun m => |x m|)
              (b := n)) hn_mem)
    have : |x n| ≤
        max (|x M| + 1) ((Finset.range (M + 1)).sup' hne (fun n => |x n|)) :=
      le_max_of_le_right hprefix
    simpa [B] using this
  · have hge : M ≤ n := le_of_not_gt hlt
    have htail' : |x n| ≤ |x M| + 1 := htail hge
    have : |x n| ≤
        max (|x M| + 1) ((Finset.range (M + 1)).sup' hne (fun n => |x n|)) :=
      le_trans htail' (le_max_left _ _)
    simpa [B] using this

/- A convergent real sequence is Cauchy (ε/2 argument). -/
lemma convergentSequence_cauchySequence {x : RealSequence} :
    ConvergentSequence x → CauchySequence x := by
  intro hx
  rcases hx with ⟨l, hl⟩
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases hl (ε / 2) hε2 with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n k hn hk
  have hn' := hM n hn
  have hk' := hM k hk
  have htriangle :
      |x n - x k| ≤ |x n - l| + |x k - l| := by
    calc
      |x n - x k| = |(x n - l) + (l - x k)| := by ring_nf
      _ ≤ |x n - l| + |l - x k| := by
        simpa using (abs_add_le (x n - l) (l - x k))
      _ = |x n - l| + |x k - l| := by
        simp [abs_sub_comm]
  have hsum : |x n - l| + |x k - l| < ε := by nlinarith
  exact lt_of_le_of_lt htriangle hsum

/- A Cauchy real sequence converges by completeness of `ℝ`. -/
lemma cauchySequence_convergentSequence {x : RealSequence} :
    CauchySequence x → ConvergentSequence x := by
  intro hx
  have hcx : CauchySeq x := (cauchySequence_iff_cauchySeq x).1 hx
  rcases cauchySeq_tendsto_of_complete hcx with ⟨l, hl⟩
  exact ⟨l, (convergesTo_iff_tendsto x l).2 hl⟩

/- Theorem 2.4.5: A sequence of real numbers is Cauchy if and only if it
converges (using completeness of `ℝ`). -/
theorem cauchySequence_iff_convergentSequence (x : RealSequence) :
    CauchySequence x ↔ ConvergentSequence x := by
  constructor
  · exact cauchySequence_convergentSequence
  · exact convergentSequence_cauchySequence
end Section04
end Chap02
