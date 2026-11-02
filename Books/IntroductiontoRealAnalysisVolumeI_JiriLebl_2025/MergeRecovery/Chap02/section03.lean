import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section03
import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.MergeRecovery.Chap02.section02
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Real
import ReasLib.Analysis.Real.TailExtrema
import ReasLib.MergeRecovery.PrivateAccess

section Chap02
section Section03

/- The upper tail supremum sequence `a_n = sup { x_k | k ≥ n }` attached to a
real sequence `x`. -/
noncomputable def source0_limsupSequence (x : RealSequence) : ℝ :=
  sInf (Set.range (tailSupSequence x))

/- The limit inferior of a real sequence, realized as the supremum of the tail
infima. -/
theorem source0_limsup_liminf_properties (x : RealSequence) (hx : BoundedSequence x) :
    MonotoneDecreasingSequence (tailSupSequence x) ∧
      MonotoneIncreasingSequence (tailInfSequence x) ∧
        ConvergentSequence (tailSupSequence x) ∧
          ConvergentSequence (tailInfSequence x) ∧
            source0_limsupSequence x = sInf (Set.range (tailSupSequence x)) ∧
              liminfSequence x = sSup (Set.range (tailInfSequence x)) ∧
                liminfSequence x ≤ source0_limsupSequence x := by
  classical
  obtain ⟨B, hB⟩ := hx
  have h_upper : ∀ n, x n ≤ B := fun n => (abs_le.mp (hB n)).2
  have h_lower : ∀ n, -B ≤ x n := fun n => (abs_le.mp (hB n)).1
  let A : ℕ → Set ℝ := fun n => {y : ℝ | ∃ k ≥ n, y = x k}
  have hNonempty : ∀ n, (A n).Nonempty := fun n => ⟨x n, ⟨n, le_rfl, rfl⟩⟩
  have hBddAbove : ∀ n, BddAbove (A n) := by
    intro n
    refine ⟨B, ?_⟩
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    exact h_upper k
  have hBddBelow : ∀ n, BddBelow (A n) := by
    intro n
    refine ⟨-B, ?_⟩
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    exact h_lower k
  -- Monotonicity of the tail supremum sequence.
  have hmonoSup : MonotoneDecreasingSequence (tailSupSequence x) := by
    intro n
    have hsubset : A (n + 1) ⊆ A n := by
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact ⟨k, le_trans (Nat.le_succ n) hk, rfl⟩
    have h := csSup_le_csSup (hBddAbove n) (hNonempty (n + 1)) hsubset
    simpa [tailSupSequence, A, Nat.succ_eq_add_one] using h
  -- Monotonicity of the tail infimum sequence.
  have hmonoInf : MonotoneIncreasingSequence (tailInfSequence x) := by
    intro n
    have hsubset : A (n + 1) ⊆ A n := by
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact ⟨k, le_trans (Nat.le_succ n) hk, rfl⟩
    have h := csInf_le_csInf (hBddBelow n) (hNonempty (n + 1)) hsubset
    simpa [tailInfSequence, A, Nat.succ_eq_add_one] using h
  -- Boundedness of the tail supremum sequence.
  have hBoundSup : BoundedSequence (tailSupSequence x) := by
    refine ⟨B, ?_⟩
    intro n
    have hupper : tailSupSequence x n ≤ B := by
      dsimp [tailSupSequence, A]
      refine csSup_le (hNonempty n) ?_
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact h_upper k
    have hlower : -B ≤ tailSupSequence x n := by
      have hmem : x n ∈ A n := ⟨n, le_rfl, rfl⟩
      have hxge : -B ≤ x n := h_lower n
      have hsup : x n ≤ tailSupSequence x n := by
        simpa [tailSupSequence, A] using (le_csSup (hBddAbove n) hmem)
      exact le_trans hxge hsup
    exact abs_le.mpr ⟨hlower, hupper⟩
  -- Boundedness of the tail infimum sequence.
  have hBoundInf : BoundedSequence (tailInfSequence x) := by
    refine ⟨B, ?_⟩
    intro n
    have hupper : tailInfSequence x n ≤ B := by
      have hmem : x n ∈ A n := ⟨n, le_rfl, rfl⟩
      have hinf_le : tailInfSequence x n ≤ x n := by
        simpa [tailInfSequence, A] using (csInf_le (hBddBelow n) hmem)
      exact le_trans hinf_le (h_upper n)
    have hlower : -B ≤ tailInfSequence x n := by
      dsimp [tailInfSequence, A]
      refine le_csInf (hNonempty n) ?_
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact h_lower k
    exact abs_le.mpr ⟨hlower, hupper⟩
  -- Convergence of both tail sequences by the monotone convergence theorem.
  have hconvSup :
      ConvergesTo (tailSupSequence x) (sInf (Set.range (tailSupSequence x))) :=
    monotoneDecreasingSequence_tendsto_inf hmonoSup hBoundSup
  have hconvInf :
      ConvergesTo (tailInfSequence x) (sSup (Set.range (tailInfSequence x))) :=
    monotoneIncreasingSequence_tendsto_sup hmonoInf hBoundInf
  have hAntitoneSup : Antitone (tailSupSequence x) :=
    antitone_nat_of_succ_le (by
      intro n
      simpa [Nat.succ_eq_add_one] using hmonoSup n)
  have hMonotoneInf : Monotone (tailInfSequence x) :=
    monotone_nat_of_le_succ (by
      intro n
      simpa [Nat.succ_eq_add_one] using hmonoInf n)
  have hpointwise : ∀ n, tailInfSequence x n ≤ tailSupSequence x n := by
    intro n
    have hmem : x n ∈ A n := ⟨n, le_rfl, rfl⟩
    have hinf_le : tailInfSequence x n ≤ x n := by
      simpa [tailInfSequence, A] using (csInf_le (hBddBelow n) hmem)
    have hsup_ge : x n ≤ tailSupSequence x n := by
      simpa [tailSupSequence, A] using (le_csSup (hBddAbove n) hmem)
    exact le_trans hinf_le hsup_ge
  have hlim_le : liminfSequence x ≤ source0_limsupSequence x := by
    have hUpper : ∀ m, liminfSequence x ≤ tailSupSequence x m := by
      intro m
      have hnonemptyRange :
          (Set.range (tailInfSequence x)).Nonempty :=
        ⟨tailInfSequence x 0, ⟨0, rfl⟩⟩
      refine csSup_le hnonemptyRange ?_
      intro y hy
      rcases hy with ⟨n, rfl⟩
      cases le_total m n with
      | inl hmn =>
          have hsup_mono : tailSupSequence x n ≤ tailSupSequence x m :=
            hAntitoneSup hmn
          exact le_trans (hpointwise n) hsup_mono
      | inr hnm =>
          have hInf_mono : tailInfSequence x n ≤ tailInfSequence x m :=
            hMonotoneInf hnm
          exact le_trans hInf_mono (hpointwise m)
    have hRangeSup : (Set.range (tailSupSequence x)).Nonempty :=
      ⟨tailSupSequence x 0, ⟨0, rfl⟩⟩
    have hle : ∀ y ∈ Set.range (tailSupSequence x), liminfSequence x ≤ y := by
      intro y hy
      rcases hy with ⟨m, rfl⟩
      exact hUpper m
    have h := le_csInf hRangeSup hle
    simpa [liminfSequence, source0_limsupSequence] using h
  refine ⟨hmonoSup, hmonoInf, ⟨_, hconvSup⟩, ⟨_, hconvInf⟩, rfl, rfl, hlim_le⟩

/- Definition 2.3.1: For a bounded real sequence `{x_n}`, define the tail
suprema `a_n = sup { x_k | k ≥ n }` and tail infima `b_n = inf { x_k | k ≥ n }`.
When the limits of these tails exist, set
`limsup_{n → ∞} x_n = lim_{n → ∞} a_n` and
`liminf_{n → ∞} x_n = lim_{n → ∞} b_n`. -/
lemma source0_limsup_liminf_def_via_tail_extrema {x : RealSequence} (hx : BoundedSequence x)
    {L_sup L_inf : ℝ}
    (h_sup : ConvergesTo (tailSupSequence x) L_sup)
    (h_inf : ConvergesTo (tailInfSequence x) L_inf) :
    source0_limsupSequence x = L_sup ∧ liminfSequence x = L_inf := by
  classical
  -- monotonicity and boundedness of the tail sequences
  rcases source0_limsup_liminf_properties x hx with
    ⟨hmonoSup, hmonoInf, hconvSupExist, hconvInfExist, hlimsup_def, hliminf_def, _⟩
  have hBoundSup : BoundedSequence (tailSupSequence x) :=
    convergentSequence_bounded hconvSupExist
  have hBoundInf : BoundedSequence (tailInfSequence x) :=
    convergentSequence_bounded hconvInfExist
  -- canonical limits supplied by monotone convergence
  have hconvSup' :
      ConvergesTo (tailSupSequence x) (sInf (Set.range (tailSupSequence x))) :=
    monotoneDecreasingSequence_tendsto_inf hmonoSup hBoundSup
  have hconvInf' :
      ConvergesTo (tailInfSequence x) (sSup (Set.range (tailInfSequence x))) :=
    monotoneIncreasingSequence_tendsto_sup hmonoInf hBoundInf
  have hsup_eq : L_sup = sInf (Set.range (tailSupSequence x)) :=
    convergesTo_unique h_sup hconvSup'
  have hinf_eq : L_inf = sSup (Set.range (tailInfSequence x)) :=
    convergesTo_unique h_inf hconvInf'
  constructor
  · calc
      source0_limsupSequence x = sInf (Set.range (tailSupSequence x)) := rfl
      _ = L_sup := by simp [hsup_eq]
  · calc
      liminfSequence x = sSup (Set.range (tailInfSequence x)) := rfl
      _ = L_inf := by simp [hinf_eq]

/- Example 2.3.3: For the sequence defined by
`xₙ = (n + 1) / n` when `n` is odd and `xₙ = 0` when `n` is even, the limit
inferior is `0`, the limit superior is `1`, and the sequence does not
converge. -/
lemma source0_limsupLiminfExample_values :
    liminfSequence limsupLiminfExampleSequence = 0 ∧
      source0_limsupSequence limsupLiminfExampleSequence = 1 ∧
        ¬ ConvergentSequence limsupLiminfExampleSequence := by
  classical
  have hbounded : BoundedSequence limsupLiminfExampleSequence := by
    refine ⟨2, ?_⟩
    intro n
    have h := limsupLiminfExampleSequence_bounds n
    have hnonneg := h.1
    have hle := h.2
    have habs : |limsupLiminfExampleSequence n| =
        limsupLiminfExampleSequence n :=
      abs_of_nonneg hnonneg
    simpa [habs] using hle
  have hprops :=
    source0_limsup_liminf_properties limsupLiminfExampleSequence hbounded
  rcases hprops with
    ⟨hmonoSup, _, ⟨_, hconvSup⟩, _, hlimsup_eq, _, _⟩
  -- bounds for the tail supremum sequence
  have hBoundSup : BoundedSequence (tailSupSequence limsupLiminfExampleSequence) := by
    refine ⟨2, ?_⟩
    intro n
    have hnonempty :
        ({y : ℝ | ∃ k ≥ n, y = limsupLiminfExampleSequence k}).Nonempty :=
      ⟨limsupLiminfExampleSequence n, ⟨n, le_rfl, rfl⟩⟩
    have hupper :
        tailSupSequence limsupLiminfExampleSequence n ≤ 2 := by
      dsimp [tailSupSequence]
      refine csSup_le hnonempty ?_
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact (limsupLiminfExampleSequence_bounds k).2
    have hBdd :
        BddAbove {y : ℝ | ∃ k ≥ n, y = limsupLiminfExampleSequence k} := by
      refine ⟨2, ?_⟩
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact (limsupLiminfExampleSequence_bounds k).2
    have hzero_mem :
        0 ∈ {y : ℝ | ∃ k ≥ n, y = limsupLiminfExampleSequence k} := by
      refine ⟨2 * n + 1, ?_, ?_⟩
      · nlinarith
      · simp [limsupLiminfExampleSequence, Nat.succ_eq_add_one, Nat.odd_add]
    have hnonneg : 0 ≤ tailSupSequence limsupLiminfExampleSequence n := by
      have h := le_csSup hBdd hzero_mem
      simpa [tailSupSequence] using h
    have habs : |tailSupSequence limsupLiminfExampleSequence n| =
        tailSupSequence limsupLiminfExampleSequence n :=
      abs_of_nonneg hnonneg
    simpa [habs] using hupper
  have hconvSup_inf :
      ConvergesTo (tailSupSequence limsupLiminfExampleSequence)
        (sInf (Set.range (tailSupSequence limsupLiminfExampleSequence))) :=
    monotoneDecreasingSequence_tendsto_inf hmonoSup hBoundSup
  -- compute liminf directly
  have hliminf :
      liminfSequence limsupLiminfExampleSequence = 0 := by
    have hrange :
        Set.range (tailInfSequence limsupLiminfExampleSequence) = {0} := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨n, rfl⟩
        simp [limsupLiminfExample_tailInf_zero n]
      · intro hx
        rcases hx with rfl
        exact ⟨0, by simp [limsupLiminfExample_tailInf_zero]⟩
    simp [liminfSequence, hrange]
  -- compute limsup using convergence of the tail suprema
  have hsup_sInf :
      sInf (Set.range (tailSupSequence limsupLiminfExampleSequence)) = 1 :=
    convergesTo_unique hconvSup_inf limsupLiminfExample_tailSup_tendsto_one
  have hlimsup :
      source0_limsupSequence limsupLiminfExampleSequence = 1 := by
    simpa [hlimsup_eq] using hsup_sInf
  -- divergence via two subsequences with distinct limits
  have hconst_odd :
      (fun i : ℕ => limsupLiminfExampleSequence (2 * i + 1)) =
        fun _ : ℕ => (0 : ℝ) := by
    funext i
    simp [limsupLiminfExampleSequence, Nat.succ_eq_add_one, Nat.odd_add]
  have hodd_const :
      ConvergesTo (fun i : ℕ => limsupLiminfExampleSequence (2 * i + 1)) 0 := by
    simpa [hconst_odd] using (constant_seq_converges (0 : ℝ))
  have hparity_even (i : ℕ) : Odd (Nat.succ (2 * i)) := by
    refine ⟨i, by simp [Nat.succ_eq_add_one]⟩
  have hconst_even :
      (fun i : ℕ => tailSupSequence limsupLiminfExampleSequence (2 * i)) =
        fun i : ℕ => limsupLiminfExampleSequence (2 * i) := by
    funext i
    have h := limsupLiminfExample_tailSup_formula (2 * i)
    have hodd : Odd (Nat.succ (2 * i)) := hparity_even i
    have hs : (2 * i).succ = 2 * i + 1 := by
      simp [Nat.succ_eq_add_one]
    simp [hodd] at h
    simpa [limsupLiminfExampleSequence, hodd, hs] using h
  have hsub_even_sup :
      ConvergesTo (fun i : ℕ =>
        tailSupSequence limsupLiminfExampleSequence (2 * i)) 1 :=
    convergesTo_subsequence limsupLiminfExample_tailSup_tendsto_one
      ⟨fun i => 2 * i, by
        intro i j hij
        nlinarith⟩
  have hsub_even :
      ConvergesTo (fun i : ℕ => limsupLiminfExampleSequence (2 * i)) 1 := by
    simpa [hconst_even] using hsub_even_sup
  have hnotconv : ¬ ConvergentSequence limsupLiminfExampleSequence := by
    intro hconv
    rcases hconv with ⟨L, hL⟩
    have hodd_lim :
        ConvergesTo (fun i : ℕ => limsupLiminfExampleSequence (2 * i + 1)) L :=
      convergesTo_subsequence (x := limsupLiminfExampleSequence) (l := L) hL
        ⟨fun i => 2 * i + 1, by
          intro i j hij
          nlinarith⟩
    have hodd_eq : L = 0 :=
      convergesTo_unique hodd_lim hodd_const
    have heven_lim :
        ConvergesTo (fun i : ℕ => limsupLiminfExampleSequence (2 * i)) L :=
      convergesTo_subsequence (x := limsupLiminfExampleSequence) (l := L) hL
        ⟨fun i => 2 * i, by
          intro i j hij
          nlinarith⟩
    have heven_eq : L = 1 :=
      convergesTo_unique heven_lim hsub_even
    linarith
  exact ⟨hliminf, hlimsup, hnotconv⟩


/- Theorem 2.3.4: For a bounded sequence `{x_n}`, there is a subsequence whose
limit equals `limsup_{n → ∞} x_n`, and (possibly another) subsequence whose
limit equals `liminf_{n → ∞} x_n`. -/
theorem source0_subsequence_converging_to_limsup_liminf {x : RealSequence}
    (hx : BoundedSequence x) :
    (∃ s : RealSubsequence x, ConvergesTo (s.asSequence) (source0_limsupSequence x)) ∧
      ∃ s : RealSubsequence x, ConvergesTo (s.asSequence) (liminfSequence x) := by
  classical
  obtain ⟨B, hB⟩ := hx
  have hUpper : ∀ n, x n ≤ B := fun n => (abs_le.mp (hB n)).2
  have hLower : ∀ n, -B ≤ x n := fun n => (abs_le.mp (hB n)).1
  -- helper: approximate a tail supremum by a term of the sequence
  have h_sup_approx :
      ∀ n (ε : ℝ), 0 < ε → ∃ m ≥ n, tailSupSequence x n - x m < ε := by
    intro n ε hε
    classical
    let S : Set ℝ := {y : ℝ | ∃ k ≥ n, y = x k}
    have hnonempty : S.Nonempty := ⟨x n, ⟨n, le_rfl, rfl⟩⟩
    have hBdd : BddAbove S := by
      refine ⟨B, ?_⟩
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact hUpper k
    have hlt : tailSupSequence x n - ε < tailSupSequence x n :=
      sub_lt_self _ hε
    have hlt' : tailSupSequence x n - ε < sSup S := by
      simpa [tailSupSequence, S] using hlt
    obtain ⟨y, hyS, hygt⟩ := exists_lt_of_lt_csSup hnonempty hlt'
    rcases hyS with ⟨m, hm, rfl⟩
    have hdiff : tailSupSequence x n - x m < ε := by linarith
    exact ⟨m, hm, hdiff⟩
  -- helper: approximate a tail infimum by a term of the sequence
  have h_inf_approx :
      ∀ n (ε : ℝ), 0 < ε → ∃ m ≥ n, x m - tailInfSequence x n < ε := by
    intro n ε hε
    let S : Set ℝ := {y : ℝ | ∃ k ≥ n, y = x k}
    have hnonempty : S.Nonempty := ⟨x n, ⟨n, le_rfl, rfl⟩⟩
    have hBddBelow : BddBelow S := by
      refine ⟨-B, ?_⟩
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact hLower k
    have hlt : tailInfSequence x n < tailInfSequence x n + ε := by linarith
    obtain ⟨y, hyS, hylt⟩ :=
      exists_lt_of_csInf_lt (hs := hnonempty) (hb := hlt)
    rcases hyS with ⟨m, hm, rfl⟩
    refine ⟨m, hm, ?_⟩
    linarith
  -- indices for the limsup subsequence
  let idx : ℕ → ℕ :=
    fun n =>
      Nat.recOn n (motive := fun _ => ℕ) 0
        (fun k ih =>
          Classical.choose
            (h_sup_approx (ih + 1) ((1 : ℝ) / (k + 2)) (by
              have hpos : 0 < (k + 2 : ℝ) := by nlinarith
              exact one_div_pos.mpr hpos)))
  have hidx_step :
      ∀ k, idx (k + 1) ≥ idx k + 1 ∧
        tailSupSequence x (idx k + 1) - x (idx (k + 1)) < (1 : ℝ) / (k + 2) :=
    by
      intro k
      classical
      have hpos : 0 < (1 : ℝ) / (k + 2) := by
        have hpos' : 0 < (k + 2 : ℝ) := by nlinarith
        exact one_div_pos.mpr hpos'
      have h :=
        Classical.choose_spec
          (h_sup_approx (idx k + 1) ((1 : ℝ) / (k + 2)) hpos)
      have hge : idx (k + 1) ≥ idx k + 1 := by
        simpa [idx] using h.1
      have hclose :
          tailSupSequence x (idx k + 1) - x (idx (k + 1)) <
            (1 : ℝ) / (k + 2) := by
        simpa [idx] using h.2
      exact ⟨hge, hclose⟩
  have hstrict_idx : StrictMono idx := by
    refine strictMono_nat_of_lt_succ ?_
    intro k
    have hge := (hidx_step k).1
    exact lt_of_lt_of_le (Nat.lt_succ_self (idx k)) hge
  -- BddAbove witnesses for later use
  have hBddAbove_set :
      ∀ n, BddAbove {y : ℝ | ∃ k ≥ n, y = x k} := by
    intro n
    refine ⟨B, ?_⟩
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    exact hUpper k
  -- reusable properties of the tail extremal sequences
  have hprops := source0_limsup_liminf_properties x ⟨B, hB⟩
  rcases hprops with ⟨hmonoSup, hmonoInf, _, _, _, _, _⟩
  -- boundedness of the tail extremal sequences
  have hBoundSup : BoundedSequence (tailSupSequence x) := by
    refine ⟨B, ?_⟩
    intro n
    have hnonempty :
        ({y : ℝ | ∃ k ≥ n, y = x k}).Nonempty :=
      ⟨x n, ⟨n, le_rfl, rfl⟩⟩
    have hupper : tailSupSequence x n ≤ B := by
      dsimp [tailSupSequence]
      refine csSup_le hnonempty ?_
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact hUpper k
    have hmem : x n ∈ {y : ℝ | ∃ k ≥ n, y = x k} := ⟨n, le_rfl, rfl⟩
    have hsup : x n ≤ tailSupSequence x n := by
      have h := le_csSup (hBddAbove_set n) hmem
      simpa [tailSupSequence] using h
    have hlower : -B ≤ tailSupSequence x n := le_trans (hLower n) hsup
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hBoundInf : BoundedSequence (tailInfSequence x) := by
    refine ⟨B, ?_⟩
    intro n
    have hnonempty :
        ({y : ℝ | ∃ k ≥ n, y = x k}).Nonempty :=
      ⟨x n, ⟨n, le_rfl, rfl⟩⟩
    have hBddBelow :
        BddBelow {y : ℝ | ∃ k ≥ n, y = x k} := by
      refine ⟨-B, ?_⟩
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact hLower k
    have hmem : x n ∈ {y : ℝ | ∃ k ≥ n, y = x k} := ⟨n, le_rfl, rfl⟩
    have hinf : tailInfSequence x n ≤ x n := by
      have h := csInf_le hBddBelow hmem
      simpa [tailInfSequence] using h
    have hupper : tailInfSequence x n ≤ B := le_trans hinf (hUpper n)
    have hge : -B ≤ tailInfSequence x n := by
      refine le_csInf hnonempty ?_
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact hLower k
    exact abs_le.mpr ⟨hge, hupper⟩
  -- inequalities for the difference `tailSup - x` along the subsequence
  have hAntitoneSup : Antitone (tailSupSequence x) :=
    antitone_nat_of_succ_le (by
      intro n
      simpa [Nat.succ_eq_add_one] using hmonoSup n)
  have h_diff_bound :
      ∀ k, |tailSupSequence x (idx (k + 1)) - x (idx (k + 1))| <
        (1 : ℝ) / (k + 2) := by
    intro k
    have hmono :=
      hAntitoneSup ((hidx_step k).1)
    have hle :
        tailSupSequence x (idx (k + 1)) - x (idx (k + 1)) ≤
          tailSupSequence x (idx k + 1) - x (idx (k + 1)) := by linarith
    have hclose := (hidx_step k).2
    have hlt :
        tailSupSequence x (idx (k + 1)) - x (idx (k + 1)) <
          (1 : ℝ) / (k + 2) :=
      lt_of_le_of_lt hle hclose
    have hnonneg :
        0 ≤ tailSupSequence x (idx (k + 1)) - x (idx (k + 1)) := by
      have hmem :
          x (idx (k + 1)) ∈ {y : ℝ | ∃ t ≥ idx (k + 1), y = x t} :=
        ⟨idx (k + 1), le_rfl, rfl⟩
      have hsup :
          x (idx (k + 1)) ≤ tailSupSequence x (idx (k + 1)) := by
        have h := le_csSup (hBddAbove_set (idx (k + 1))) hmem
        simpa [tailSupSequence] using h
      linarith
    have habs : |tailSupSequence x (idx (k + 1)) - x (idx (k + 1))| =
        tailSupSequence x (idx (k + 1)) - x (idx (k + 1)) :=
      abs_of_nonneg hnonneg
    simpa [habs] using hlt
  -- define the error sequence along the subsequence
  let d : RealSequence :=
    fun k => tailSupSequence x (idx k) - x (idx k)
  have hd_nonneg : ∀ k, 0 ≤ d k := by
    intro k
    have hmem : x (idx k) ∈ {y : ℝ | ∃ t ≥ idx k, y = x t} :=
      ⟨idx k, le_rfl, rfl⟩
    have h := le_csSup (hBddAbove_set (idx k)) hmem
    have hsup : x (idx k) ≤ tailSupSequence x (idx k) := by
      simpa [tailSupSequence] using h
    linarith [hsup]
  have hd_bound :
      ∀ k, d (k + 1) ≤ (1 : ℝ) / (k + 2) := by
    intro k
    have hpos :=
      h_diff_bound k
    have hle_abs : d (k + 1) = |d (k + 1)| :=
      (abs_of_nonneg (hd_nonneg (k + 1))).symm
    have hpos' : |d (k + 1)| < (1 : ℝ) / (k + 2) := by
      simpa [d] using hpos
    linarith
  -- the error sequence (shifted) converges to zero by squeeze
  have hconst0 : ConvergesTo (fun _ : ℕ => (0 : ℝ)) 0 :=
    constant_seq_converges 0
  have hinv_shift : ConvergesTo (fun k : ℕ => ((k : ℝ) + 2)⁻¹) 0 := by
    have hconv :
        ConvergesTo (fun n : ℕ => (↑n + 1)⁻¹) 0 := by
      simpa [one_div] using inv_nat_converges_to_zero
    have htail :
        ConvergesTo
          (source0_sequenceTail (fun n : ℕ => (↑n + 1)⁻¹) 0) 0 :=
      by
        simpa [source0_sequenceTail] using
          (source0_convergesTo_tail_of_converges
            (x := fun n : ℕ => (↑n + 1)⁻¹) (K := 0) hconv)
    have htail_simp :
        source0_sequenceTail (fun n : ℕ => (↑n + 1)⁻¹) 0 =
          fun k : ℕ => ((k : ℝ) + 2)⁻¹ := by
      funext k
      simp [source0_sequenceTail]
      ring
    simpa [htail_simp] using htail
  have hd_tail_zero :
      ConvergesTo (fun k : ℕ => d (k + 1)) 0 :=
    squeeze_converges
      (a := fun _ : ℕ => (0 : ℝ))
      (b := fun k : ℕ => ((k : ℝ) + 2)⁻¹)
      (x := fun k : ℕ => d (k + 1)) (l := 0)
      (by intro k; exact hd_nonneg (k + 1))
      (by
        intro k
        have hb := hd_bound k
        simpa [one_div, Nat.cast_add, Nat.cast_one,
          add_comm, add_left_comm, add_assoc] using hb)
      hconst0 hinv_shift
  have hd_zero : ConvergesTo d 0 :=
    source0_convergesTo_of_tail_converges 0 hd_tail_zero
  -- convergence of the tail supremum sequence
  have hconvSupL :
      ConvergesTo (tailSupSequence x) (source0_limsupSequence x) := by
    simpa [source0_limsupSequence] using
      (monotoneDecreasingSequence_tendsto_inf hmonoSup hBoundSup)
  have hconvSup_subseq :
      ConvergesTo (fun k => tailSupSequence x (idx k))
        (source0_limsupSequence x) :=
    convergesTo_subsequence (x := tailSupSequence x) (l := source0_limsupSequence x)
      hconvSupL ⟨idx, hstrict_idx⟩
  -- combine convergences to get the limsup subsequence
  have hsub_eq :
      (fun k => tailSupSequence x (idx k) - d k) =
        fun k => x (idx k) := by
    funext k
    simp [d]
  have hsub_conv :
      ConvergesTo (fun k => x (idx k)) (source0_limsupSequence x) := by
    have h := limit_sub_of_convergent
      (x := fun k => tailSupSequence x (idx k))
      (y := d) (l := source0_limsupSequence x) (m := 0)
      hconvSup_subseq hd_zero
    simpa [hsub_eq] using h
  have h_limsup_subsequence :
      ∃ s : RealSubsequence x,
        ConvergesTo (s.asSequence) (source0_limsupSequence x) :=
    ⟨⟨idx, hstrict_idx⟩, by simpa [RealSubsequence.asSequence] using! hsub_conv⟩
  -- indices for the liminf subsequence
  let idxInf : ℕ → ℕ :=
    fun n =>
      Nat.recOn n (motive := fun _ => ℕ) 0
        (fun k ih =>
          Classical.choose
            (h_inf_approx (ih + 1) ((1 : ℝ) / (k + 2)) (by
              have hpos : 0 < (k + 2 : ℝ) := by nlinarith
              exact one_div_pos.mpr hpos)))
  have hidxInf_step :
      ∀ k, idxInf (k + 1) ≥ idxInf k + 1 ∧
        x (idxInf (k + 1)) - tailInfSequence x (idxInf k + 1) <
          (1 : ℝ) / (k + 2) := by
    intro k
    classical
    have hpos : 0 < (1 : ℝ) / (k + 2) := by
      have hpos' : 0 < (k + 2 : ℝ) := by nlinarith
      exact one_div_pos.mpr hpos'
    have h :=
      Classical.choose_spec
        (h_inf_approx (idxInf k + 1) ((1 : ℝ) / (k + 2)) hpos)
    have hge : idxInf (k + 1) ≥ idxInf k + 1 := by
      simpa [idxInf] using h.1
    have hclose :
        x (idxInf (k + 1)) - tailInfSequence x (idxInf k + 1) <
          (1 : ℝ) / (k + 2) := by
      simpa [idxInf] using h.2
    exact ⟨hge, hclose⟩
  have hstrict_idxInf : StrictMono idxInf := by
    refine strictMono_nat_of_lt_succ ?_
    intro k
    have hge := (hidxInf_step k).1
    exact lt_of_lt_of_le (Nat.lt_succ_self (idxInf k)) hge
  have hMonotoneInf : Monotone (tailInfSequence x) :=
    monotone_nat_of_le_succ (by
      intro n
      simpa [Nat.succ_eq_add_one] using hmonoInf n)
  have hInf_diff_bound :
      ∀ k, |x (idxInf (k + 1)) - tailInfSequence x (idxInf (k + 1))| <
        (1 : ℝ) / (k + 2) := by
    intro k
    have hmono := hMonotoneInf ((hidxInf_step k).1)
    have hle :
        x (idxInf (k + 1)) - tailInfSequence x (idxInf (k + 1)) ≤
          x (idxInf (k + 1)) - tailInfSequence x (idxInf k + 1) := by linarith
    have hclose := (hidxInf_step k).2
    have hlt :
        x (idxInf (k + 1)) - tailInfSequence x (idxInf (k + 1)) <
          (1 : ℝ) / (k + 2) :=
      lt_of_le_of_lt hle hclose
    have hnonneg :
        0 ≤ x (idxInf (k + 1)) - tailInfSequence x (idxInf (k + 1)) := by
      have hmem : x (idxInf (k + 1)) ∈
          {y : ℝ | ∃ t ≥ idxInf (k + 1), y = x t} :=
        ⟨idxInf (k + 1), le_rfl, rfl⟩
      have hinf :
          tailInfSequence x (idxInf (k + 1)) ≤ x (idxInf (k + 1)) := by
        have h := csInf_le (by
          refine ⟨-B, ?_⟩
          intro y hy
          rcases hy with ⟨t, ht, rfl⟩
          exact hLower t) hmem
        simpa [tailInfSequence] using h
      linarith
    have habs :
        |x (idxInf (k + 1)) - tailInfSequence x (idxInf (k + 1))| =
          x (idxInf (k + 1)) - tailInfSequence x (idxInf (k + 1)) :=
      abs_of_nonneg hnonneg
    simpa [habs] using hlt
  -- error sequence for liminf
  let dInf : RealSequence :=
    fun k => x (idxInf k) - tailInfSequence x (idxInf k)
  have hdInf_nonneg : ∀ k, 0 ≤ dInf k := by
    intro k
    have hmem :
        x (idxInf k) ∈ {y : ℝ | ∃ t ≥ idxInf k, y = x t} :=
      ⟨idxInf k, le_rfl, rfl⟩
    have hinf :=
      csInf_le (by
        refine ⟨-B, ?_⟩
        intro y hy
        rcases hy with ⟨t, ht, rfl⟩
        exact hLower t) hmem
    have hle : tailInfSequence x (idxInf k) ≤ x (idxInf k) := by
      simpa [tailInfSequence] using hinf
    linarith
  have hdInf_bound :
      ∀ k, dInf (k + 1) ≤ (1 : ℝ) / (k + 2) := by
    intro k
    have hpos : |dInf (k + 1)| < (1 : ℝ) / (k + 2) := by
      simpa [dInf] using hInf_diff_bound k
    have habs :
        |dInf (k + 1)| = dInf (k + 1) :=
      abs_of_nonneg (hdInf_nonneg (k + 1))
    linarith
  have hdInf_tail_zero :
      ConvergesTo (fun k : ℕ => dInf (k + 1)) 0 :=
    squeeze_converges
      (a := fun _ : ℕ => (0 : ℝ))
      (b := fun k : ℕ => ((k : ℝ) + 2)⁻¹)
      (x := fun k : ℕ => dInf (k + 1)) (l := 0)
      (by intro k; exact hdInf_nonneg (k + 1))
      (by
        intro k
        have hb := hdInf_bound k
        simpa [one_div, Nat.cast_add, Nat.cast_one,
          add_comm, add_left_comm, add_assoc] using hb)
      hconst0 hinv_shift
  have hdInf_zero : ConvergesTo dInf 0 :=
    source0_convergesTo_of_tail_converges 0 hdInf_tail_zero
  have hconvInfL :
      ConvergesTo (tailInfSequence x) (liminfSequence x) := by
    simpa [liminfSequence] using
      (monotoneIncreasingSequence_tendsto_sup hmonoInf hBoundInf)
  have hconvInf_subseq :
      ConvergesTo (fun k => tailInfSequence x (idxInf k))
        (liminfSequence x) :=
    convergesTo_subsequence (x := tailInfSequence x) (l := liminfSequence x)
      hconvInfL ⟨idxInf, hstrict_idxInf⟩
  have hsub_eq_inf :
      (fun k => tailInfSequence x (idxInf k) + dInf k) =
        fun k => x (idxInf k) := by
    funext k
    dsimp [dInf]
    ring
  have hsub_inf_conv :
      ConvergesTo (fun k => x (idxInf k)) (liminfSequence x) := by
    have h := limit_add_of_convergent
      (x := fun k => tailInfSequence x (idxInf k))
      (y := dInf) (l := liminfSequence x) (m := 0)
      hconvInf_subseq hdInf_zero
    simpa [hsub_eq_inf] using h
  have h_liminf_subsequence :
      ∃ s : RealSubsequence x,
        ConvergesTo (s.asSequence) (liminfSequence x) :=
    ⟨⟨idxInf, hstrict_idxInf⟩,
      by simpa [RealSubsequence.asSequence] using! hsub_inf_conv⟩
  exact ⟨h_limsup_subsequence, h_liminf_subsequence⟩

/- Proposition 2.3.5: A bounded sequence `{x_n}` converges if and only if its
limit inferior and limit superior coincide. Moreover, when `{x_n}` converges
to `L`, this common value equals `L`. -/
lemma source0_convergent_iff_liminf_eq_limsup {x : RealSequence} (hx : BoundedSequence x) :
    ConvergentSequence x ↔ liminfSequence x = source0_limsupSequence x := by
  constructor
  · intro hconv
    rcases hconv with ⟨L, hL⟩
    obtain ⟨h_limsup_subseq, h_liminf_subseq⟩ :=
      source0_subsequence_converging_to_limsup_liminf hx
    rcases h_limsup_subseq with ⟨sSup, hSup⟩
    rcases h_liminf_subseq with ⟨sInf, hInf⟩
    have hSup' : ConvergesTo (sSup.asSequence) L :=
      convergesTo_subsequence (x := x) (l := L) hL sSup
    have hInf' : ConvergesTo (sInf.asSequence) L :=
      convergesTo_subsequence (x := x) (l := L) hL sInf
    have hlimsup_eq : L = source0_limsupSequence x :=
      convergesTo_unique hSup' hSup
    have hliminf_eq : L = liminfSequence x :=
      convergesTo_unique hInf' hInf
    calc
      liminfSequence x = L := hliminf_eq.symm
      _ = source0_limsupSequence x := hlimsup_eq
  · intro hEq
    obtain ⟨B, hB⟩ := hx
    have hUpper : ∀ n, x n ≤ B := fun n => (abs_le.mp (hB n)).2
    have hLower : ∀ n, -B ≤ x n := fun n => (abs_le.mp (hB n)).1
    have hmem :
        ∀ n, x n ∈ {y : ℝ | ∃ k ≥ n, y = x k} :=
      fun n => ⟨n, le_rfl, rfl⟩
    have hBddAbove :
        ∀ n, BddAbove {y : ℝ | ∃ k ≥ n, y = x k} := by
      intro n
      refine ⟨B, ?_⟩
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact hUpper k
    have hBddBelow :
        ∀ n, BddBelow {y : ℝ | ∃ k ≥ n, y = x k} := by
      intro n
      refine ⟨-B, ?_⟩
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      exact hLower k
    have h_inf_le : ∀ n, tailInfSequence x n ≤ x n := by
      intro n
      have h := csInf_le (hBddBelow n) (hmem n)
      simpa [tailInfSequence] using h
    have h_le_sup : ∀ n, x n ≤ tailSupSequence x n := by
      intro n
      have h := le_csSup (hBddAbove n) (hmem n)
      simpa [tailSupSequence] using h
    have hprops := source0_limsup_liminf_properties x ⟨B, hB⟩
    rcases hprops with ⟨hmonoSup, hmonoInf, _, _, hlimsup_eq, hliminf_eq, _⟩
    have hBoundSup : BoundedSequence (tailSupSequence x) := by
      refine ⟨B, ?_⟩
      intro n
      have hnonempty :
          ({y : ℝ | ∃ k ≥ n, y = x k}).Nonempty :=
        ⟨x n, ⟨n, le_rfl, rfl⟩⟩
      have hupper : tailSupSequence x n ≤ B := by
        dsimp [tailSupSequence]
        refine csSup_le hnonempty ?_
        intro y hy
        rcases hy with ⟨k, hk, rfl⟩
        exact hUpper k
      have hmem : x n ∈ {y : ℝ | ∃ k ≥ n, y = x k} := ⟨n, le_rfl, rfl⟩
      have hsup : x n ≤ tailSupSequence x n := by
        have h := le_csSup (hBddAbove n) hmem
        simpa [tailSupSequence] using h
      have hlower : -B ≤ tailSupSequence x n := le_trans (hLower n) hsup
      exact abs_le.mpr ⟨hlower, hupper⟩
    have hBoundInf : BoundedSequence (tailInfSequence x) := by
      refine ⟨B, ?_⟩
      intro n
      have hnonempty :
          ({y : ℝ | ∃ k ≥ n, y = x k}).Nonempty :=
        ⟨x n, ⟨n, le_rfl, rfl⟩⟩
      have hinf : tailInfSequence x n ≤ x n := by
        have h := csInf_le (hBddBelow n) (hmem n)
        simpa [tailInfSequence] using h
      have hupper : tailInfSequence x n ≤ B := le_trans hinf (hUpper n)
      have hge : -B ≤ tailInfSequence x n := by
        refine le_csInf hnonempty ?_
        intro y hy
        rcases hy with ⟨k, hk, rfl⟩
        exact hLower k
      exact abs_le.mpr ⟨hge, hupper⟩
    have hconvSup' :
        ConvergesTo (tailSupSequence x) (source0_limsupSequence x) := by
      have h :=
        monotoneDecreasingSequence_tendsto_inf hmonoSup hBoundSup
      simpa [hlimsup_eq] using h
    have hconvInf' :
        ConvergesTo (tailInfSequence x) (liminfSequence x) := by
      have h :=
        monotoneIncreasingSequence_tendsto_sup hmonoInf hBoundInf
      simpa [hliminf_eq] using h
    have hconv_x :
        ConvergesTo x (source0_limsupSequence x) :=
      squeeze_converges (a := tailInfSequence x) (b := tailSupSequence x)
        (x := x) (l := source0_limsupSequence x)
        (by intro n; exact h_inf_le n)
        (by intro n; exact h_le_sup n)
        (by simpa [hEq] using hconvInf')
        hconvSup'
    exact ⟨limsupSequence x, hconv_x⟩

/- See Proposition 2.3.5: for a bounded sequence that converges to `L`, the
limit equals both the limit inferior and the limit superior. -/
lemma source0_convergent_limit_eq_limsup_liminf {x : RealSequence} {L : ℝ}
    (hx : BoundedSequence x) (hconv : ConvergesTo x L) :
    liminfSequence x = L ∧ source0_limsupSequence x = L := by
  obtain ⟨h_limsup_subseq, h_liminf_subseq⟩ :=
    source0_subsequence_converging_to_limsup_liminf hx
  rcases h_limsup_subseq with ⟨sSup, hSup⟩
  rcases h_liminf_subseq with ⟨sInf, hInf⟩
  have hSup' : ConvergesTo (sSup.asSequence) L :=
    convergesTo_subsequence (x := x) (l := L) hconv sSup
  have hInf' : ConvergesTo (sInf.asSequence) L :=
    convergesTo_subsequence (x := x) (l := L) hconv sInf
  have hlimsup_eq : source0_limsupSequence x = L :=
    (convergesTo_unique hSup' hSup).symm
  have hliminf_eq : liminfSequence x = L :=
    (convergesTo_unique hInf' hInf).symm
  exact ⟨hliminf_eq, hlimsup_eq⟩

/- Proposition 2.3.6: For a bounded sequence `{x_n}` and any subsequence
`{x_{n_k}}`, the limit inferior of the original sequence bounds below the
subsequence's limit inferior, which in turn does not exceed its limit
superior, and this limit superior is bounded above by the limit superior of
the original sequence. -/
lemma source0_limsup_liminf_subsequence_bounds {x : RealSequence} (hx : BoundedSequence x)
    (s : RealSubsequence x) :
    liminfSequence x ≤ liminfSequence (s.asSequence) ∧
      liminfSequence (s.asSequence) ≤ source0_limsupSequence (s.asSequence) ∧
        source0_limsupSequence (s.asSequence) ≤ source0_limsupSequence x := by
  classical
  obtain ⟨B, hB⟩ := hx
  have hUpper : ∀ n, x n ≤ B := fun n => (abs_le.mp (hB n)).2
  have hLower : ∀ n, -B ≤ x n := fun n => (abs_le.mp (hB n)).1
  let A : ℕ → Set ℝ := fun n => {y : ℝ | ∃ k ≥ n, y = x k}
  let C : ℕ → Set ℝ := fun n => {y : ℝ | ∃ k ≥ n, y = x (s.indices k)}
  have hNonemptyA : ∀ n, (A n).Nonempty := fun n => ⟨x n, ⟨n, le_rfl, rfl⟩⟩
  have hNonemptyC : ∀ n, (C n).Nonempty :=
    fun n => ⟨x (s.indices n), ⟨n, le_rfl, rfl⟩⟩
  have hBddAboveA : ∀ n, BddAbove (A n) := by
    intro n
    refine ⟨B, ?_⟩
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    exact hUpper k
  have hBddBelowA : ∀ n, BddBelow (A n) := by
    intro n
    refine ⟨-B, ?_⟩
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    exact hLower k
  have hBddAboveC : ∀ n, BddAbove (C n) := by
    intro n
    refine ⟨B, ?_⟩
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    exact hUpper (s.indices k)
  have hsubset : ∀ n, C n ⊆ A n := by
    intro n y hy
    rcases hy with ⟨k, hk, rfl⟩
    have hindex : k ≤ s.indices k :=
      subsequence_indices_ge_self (x := x) s k
    exact ⟨s.indices k, le_trans hk hindex, rfl⟩
  have htailSup_le : ∀ n,
      tailSupSequence (s.asSequence) n ≤ tailSupSequence x n := by
    intro n
    have h := csSup_le_csSup (hBddAboveA n) (hNonemptyC n) (hsubset n)
    simpa [tailSupSequence, A, C] using! h
  have htailInf_le : ∀ n,
      tailInfSequence x n ≤ tailInfSequence (s.asSequence) n := by
    intro n
    have h := csInf_le_csInf (hBddBelowA n) (hNonemptyC n) (hsubset n)
    simpa [tailInfSequence, A, C] using! h
  have hbounded_subseq : BoundedSequence (s.asSequence) := by
    refine ⟨B, ?_⟩
    intro n
    have h := hB (s.indices n)
    simpa [RealSubsequence.asSequence] using h
  -- middle inequality from general liminf/limsup bounds
  have hmid :
      liminfSequence (s.asSequence) ≤ source0_limsupSequence (s.asSequence) := by
    have hprops := source0_limsup_liminf_properties (s.asSequence) hbounded_subseq
    exact hprops.2.2.2.2.2.2
  -- prepare bounds on ranges for limsup comparison
  have hBddBelow_range_supseq :
      BddBelow (Set.range (tailSupSequence (s.asSequence))) := by
    refine ⟨-B, ?_⟩
    intro y hy
    rcases hy with ⟨n, rfl⟩
    have hmem : x (s.indices n) ∈ C n := ⟨n, le_rfl, rfl⟩
    have hge_x : -B ≤ x (s.indices n) := hLower _
    have hsup : x (s.indices n) ≤ tailSupSequence (s.asSequence) n := by
      have h := le_csSup (hBddAboveC n) hmem
      simpa [tailSupSequence, C] using! h
    linarith
  have hlimsup_le_tailsup :
      ∀ n, source0_limsupSequence (s.asSequence) ≤
        tailSupSequence (s.asSequence) n := by
    intro n
    have hmem :
        tailSupSequence (s.asSequence) n ∈
          Set.range (tailSupSequence (s.asSequence)) := ⟨n, rfl⟩
    have h := csInf_le hBddBelow_range_supseq hmem
    simpa [source0_limsupSequence] using h
  have hRangeSup_nonempty :
      (Set.range (tailSupSequence x)).Nonempty :=
    ⟨tailSupSequence x 0, ⟨0, rfl⟩⟩
  have hlimsup_subseq_le :
      source0_limsupSequence (s.asSequence) ≤ source0_limsupSequence x := by
    have hle :
        ∀ y ∈ Set.range (tailSupSequence x),
          source0_limsupSequence (s.asSequence) ≤ y := by
      intro y hy
      rcases hy with ⟨n, rfl⟩
      exact le_trans (hlimsup_le_tailsup n) (htailSup_le n)
    have h := le_csInf hRangeSup_nonempty hle
    simpa [source0_limsupSequence] using h
  -- liminf comparison
  have hBddAbove_range_infs :
      BddAbove (Set.range (tailInfSequence (s.asSequence))) := by
    refine ⟨B, ?_⟩
    intro y hy
    rcases hy with ⟨n, rfl⟩
    have hmem : x (s.indices n) ∈ C n := ⟨n, le_rfl, rfl⟩
    have hinf : tailInfSequence (s.asSequence) n ≤ x (s.indices n) := by
      have h := csInf_le (by
        refine ⟨-B, ?_⟩
        intro y hy
        rcases hy with ⟨k, hk, rfl⟩
        exact hLower (s.indices k)) hmem
      simpa [tailInfSequence, C] using! h
    exact le_trans hinf (by simpa using hUpper _)
  have htailInf_le_liminf :
      ∀ n, tailInfSequence x n ≤ liminfSequence (s.asSequence) := by
    intro n
    have hmem :
        tailInfSequence (s.asSequence) n ∈
          Set.range (tailInfSequence (s.asSequence)) := ⟨n, rfl⟩
    have hle_sup :
        tailInfSequence (s.asSequence) n ≤ liminfSequence (s.asSequence) := by
      have h := le_csSup hBddAbove_range_infs hmem
      simpa [liminfSequence] using h
    exact le_trans (htailInf_le n) hle_sup
  have hRangeInf_nonempty :
      (Set.range (tailInfSequence x)).Nonempty :=
    ⟨tailInfSequence x 0, ⟨0, rfl⟩⟩
  have hliminf_le :
      liminfSequence x ≤ liminfSequence (s.asSequence) := by
    have h :=
      csSup_le hRangeInf_nonempty (by
        intro y hy
        rcases hy with ⟨n, rfl⟩
        exact htailInf_le_liminf n)
    simpa [liminfSequence] using h
  exact ⟨hliminf_le, hmid, hlimsup_subseq_le⟩

/- Theorem 2.3.8 (Bolzano--Weierstrass): Every bounded real sequence
`{x_n}` admits a convergent subsequence `{x_{n_i}}`. -/
end Section03
end Chap02
