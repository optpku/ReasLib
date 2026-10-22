module
public import ReasLib.Analysis.Real.TailExtrema
public import ReasLib.Analysis.Real.Sequence
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Order.Filter.AtTopBot.Group
public import Mathlib.Algebra.Ring.Parity


public import Mathlib.Order.LiminfLimsup
public import IntroductiontoRealAnalysisVolumeI_JiriLebl_2025.Chap02.section02

@[expose] public section Chap02
section Section03

/- Definition 2.3.1: The upper tail supremum sequence `a_n = sup { x_k | k ≥ n }`
attached to a real sequence `x`. -/
#check (_root_.tailSupSequence : RealSequence → ℕ → ℝ)

/- Definition 2.3.1: The lower tail infimum sequence `b_n = inf { x_k | k ≥ n }`
attached to a real sequence `x`. -/
#check (_root_.tailInfSequence : RealSequence → ℕ → ℝ)

/- Definition 2.3.1: The limit superior of a real sequence, realized as the
infimum of the tail suprema. -/
#check (_root_.limsupSequence : RealSequence → ℝ)

/- Definition 2.3.1: The limit inferior of a real sequence, realized as the
supremum of the tail infima. -/
#check (_root_.liminfSequence : RealSequence → ℝ)

/-- Proposition 2.3.2: For a bounded sequence `{x_n}`, with `a_n` the tail
suprema and `b_n` the tail infima as above: (i) `{a_n}` is bounded and
monotone decreasing while `{b_n}` is bounded and monotone increasing, so
`liminf_{n → ∞} x_n` and `limsup_{n → ∞} x_n` exist; (ii)
`limsup_{n → ∞} x_n = inf { a_n : n ∈ ℕ }` and
`liminf_{n → ∞} x_n = sup { b_n : n ∈ ℕ }`; (iii)
`liminf_{n → ∞} x_n ≤ limsup_{n → ∞} x_n`. -/
theorem limsup_liminf_properties (x : RealSequence) (hx : BoundedSequence x) :
    MonotoneDecreasingSequence (tailSupSequence x) ∧
      MonotoneIncreasingSequence (tailInfSequence x) ∧
        ConvergentSequence (tailSupSequence x) ∧
          ConvergentSequence (tailInfSequence x) ∧
            limsupSequence x = sInf (Set.range (tailSupSequence x)) ∧
              liminfSequence x = sSup (Set.range (tailInfSequence x)) ∧
                liminfSequence x ≤ limsupSequence x := by
  have hB := (boundedSequence_iff_isBounded_range x).1 hx
  refine ⟨(monotoneDecreasingSequence_iff_antitone _).2
      (Real.tailSupSequence_antitone hB.bddAbove),
    (monotoneIncreasingSequence_iff_monotone _).2
      (Real.tailInfSequence_monotone hB.bddBelow),
    ⟨limsupSequence x, (convergesTo_iff_tendsto _ _).2 (Real.tendsto_tailSupSequence hB)⟩,
    ⟨liminfSequence x, (convergesTo_iff_tendsto _ _).2 (Real.tendsto_tailInfSequence hB)⟩,
    rfl, rfl, ?_⟩
  rw [Real.liminfSequence_eq_filter_liminf hB, Real.limsupSequence_eq_filter_limsup hB]
  exact Filter.liminf_le_limsup hB.bddAbove.isBoundedUnder_of_range
    hB.bddBelow.isBoundedUnder_of_range

/-- Definition 2.3.1: For a bounded real sequence `{x_n}`, define the tail
suprema `a_n = sup { x_k | k ≥ n }` and tail infima `b_n = inf { x_k | k ≥ n }`.
When the limits of these tails exist, set
`limsup_{n → ∞} x_n = lim_{n → ∞} a_n` and
`liminf_{n → ∞} x_n = lim_{n → ∞} b_n`. -/
lemma limsup_liminf_def_via_tail_extrema {x : RealSequence} (hx : BoundedSequence x)
    {L_sup L_inf : ℝ}
    (h_sup : ConvergesTo (tailSupSequence x) L_sup)
    (h_inf : ConvergesTo (tailInfSequence x) L_inf) :
    limsupSequence x = L_sup ∧ liminfSequence x = L_inf := by
  have hB := (boundedSequence_iff_isBounded_range x).1 hx
  exact ⟨tendsto_nhds_unique (Real.tendsto_tailSupSequence hB)
      ((convergesTo_iff_tendsto _ _).1 h_sup),
    tendsto_nhds_unique (Real.tendsto_tailInfSequence hB)
      ((convergesTo_iff_tendsto _ _).1 h_inf)⟩

/-- Example 2.3.3: For the sequence defined by
`xₙ = (n + 1) / n` when `n` is odd and `xₙ = 0` when `n` is even, the limit
inferior is `0`, the limit superior is `1`, and the sequence does not
converge. -/
noncomputable def limsupLiminfExampleSequence : RealSequence :=
  fun n => if Odd n.succ then ((n.succ + 1 : ℝ) / n.succ) else 0

/-- The terms of the sequence in Example 2.3.3 are nonnegative and bounded by
`2`. -/
lemma limsupLiminfExampleSequence_bounds :
    ∀ n, 0 ≤ limsupLiminfExampleSequence n ∧
      limsupLiminfExampleSequence n ≤ 2 := by
  intro n
  by_cases hodd : Odd n.succ
  · have hpos : 0 < (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hrepr :
        ((n.succ + 1 : ℝ) / n.succ) = 1 + (1 : ℝ) / n.succ := by
      have hne : (n.succ : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hne]
    have hfrac_le_one : (1 : ℝ) / n.succ ≤ 1 := by
      have hle : (1 : ℝ) ≤ (n.succ : ℝ) :=
        by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
      have hpos' : 0 < (1 : ℝ) := by norm_num
      have h := one_div_le_one_div_of_le hpos' hle
      simpa using h
    have hnonneg :
        0 ≤ ((n.succ + 1 : ℝ) / n.succ) :=
      by
        have hpos' : 0 ≤ (n.succ : ℝ) := le_of_lt hpos
        exact div_nonneg (by linarith) hpos'
    have hle_two :
        ((n.succ + 1 : ℝ) / n.succ) ≤ 2 := by
      linarith [hrepr, hfrac_le_one]
    have hval :
        limsupLiminfExampleSequence n = ((n.succ + 1 : ℝ) / n.succ) := by
      simp [limsupLiminfExampleSequence, hodd]
    exact ⟨by simpa [hval] using hnonneg, by simpa [hval] using hle_two⟩
  · have hval : limsupLiminfExampleSequence n = 0 := by
      simp [limsupLiminfExampleSequence, hodd]
    exact ⟨by simp [hval], by simp [hval]⟩

/-- Every tail infimum of the sequence in Example 2.3.3 equals `0`. -/
lemma limsupLiminfExample_tailInf_zero (n : ℕ) :
    tailInfSequence limsupLiminfExampleSequence n = 0 := by
  classical
  let A : Set ℝ := {y : ℝ | ∃ k ≥ n, y = limsupLiminfExampleSequence k}
  have hnonempty : A.Nonempty :=
    ⟨limsupLiminfExampleSequence n, ⟨n, le_rfl, rfl⟩⟩
  have hLower : ∀ y ∈ A, 0 ≤ y := by
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    exact (limsupLiminfExampleSequence_bounds k).1
  have hge : 0 ≤ tailInfSequence limsupLiminfExampleSequence n := by
    refine le_csInf hnonempty ?_
    intro y hy
    exact hLower y hy
  have hzero_mem : 0 ∈ A := by
    refine ⟨2 * n + 1, ?_, ?_⟩
    · nlinarith
    · simp [limsupLiminfExampleSequence, Nat.succ_eq_add_one, Nat.odd_add]
  have hle : tailInfSequence limsupLiminfExampleSequence n ≤ 0 := by
    have hBddBelow : BddBelow A := ⟨0, hLower⟩
    simpa [tailInfSequence, A] using (csInf_le hBddBelow hzero_mem)
  exact le_antisymm hle hge

/-- The tail supremum of the sequence in Example 2.3.3 admits a closed
formula matching the textbook description. -/
lemma limsupLiminfExample_tailSup_formula (n : ℕ) :
    tailSupSequence limsupLiminfExampleSequence n =
      if Odd n.succ then ((n.succ + 1 : ℝ) / n.succ)
      else ((n.succ + 2 : ℝ) / (n.succ + 1)) := by
  classical
  let A : Set ℝ := {y : ℝ | ∃ k ≥ n, y = limsupLiminfExampleSequence k}
  have hnonempty : A.Nonempty :=
    ⟨limsupLiminfExampleSequence n, ⟨n, le_rfl, rfl⟩⟩
  have hBdd : BddAbove A := by
    refine ⟨2, ?_⟩
    intro y hy
    rcases hy with ⟨k, hk, rfl⟩
    linarith [(limsupLiminfExampleSequence_bounds k).2]
  by_cases hodd : Odd n.succ
  · -- `n` itself yields the tail supremum
    have hx_n :
        limsupLiminfExampleSequence n = ((n.succ + 1 : ℝ) / n.succ) := by
      simp [limsupLiminfExampleSequence, hodd]
    have hupper :
        ∀ y ∈ A, y ≤ limsupLiminfExampleSequence n := by
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      by_cases hkodd : Odd k.succ
      · have hle : (n.succ : ℝ) ≤ k.succ := by
          exact_mod_cast Nat.succ_le_succ hk
        have hdiv :
            (1 : ℝ) / k.succ ≤ (1 : ℝ) / n.succ :=
          one_div_le_one_div_of_le (by exact_mod_cast Nat.succ_pos n) hle
        have hxk :
            limsupLiminfExampleSequence k =
              ((k.succ + 1 : ℝ) / k.succ) := by
          simp [limsupLiminfExampleSequence, hkodd]
        have hrepr_k :
            ((k.succ + 1 : ℝ) / k.succ) = 1 + (1 : ℝ) / k.succ := by
          have hne : (k.succ : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          field_simp [hne]
        have hrepr_n :
            ((n.succ + 1 : ℝ) / n.succ) = 1 + (1 : ℝ) / n.succ := by
          have hne : (n.succ : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          field_simp [hne]
        have hfrac :
            ((k.succ + 1 : ℝ) / k.succ) ≤
              ((n.succ + 1 : ℝ) / n.succ) := by
          linarith
        simpa [hxk, hx_n] using hfrac
      · have hxk : limsupLiminfExampleSequence k = 0 := by
          simp [limsupLiminfExampleSequence, hkodd]
        have hnonneg : 0 ≤ limsupLiminfExampleSequence n :=
          (limsupLiminfExampleSequence_bounds n).1
        linarith
    have hsup_le :
        tailSupSequence limsupLiminfExampleSequence n ≤
          limsupLiminfExampleSequence n := by
      have h := csSup_le hnonempty hupper
      simpa [tailSupSequence, A] using h
    have hle_sup :
        limsupLiminfExampleSequence n ≤
          tailSupSequence limsupLiminfExampleSequence n := by
      have hmem : limsupLiminfExampleSequence n ∈ A := ⟨n, le_rfl, rfl⟩
      have h := le_csSup hBdd hmem
      simpa [tailSupSequence, A] using h
    have hEq :
        tailSupSequence limsupLiminfExampleSequence n =
          limsupLiminfExampleSequence n :=
      le_antisymm hsup_le hle_sup
    simpa [hodd, hx_n] using hEq
  · -- the first odd index in the tail is `n.succ`
    have hodd_succ : Odd n.succ.succ := (Nat.odd_add_one).2 hodd
    have hx_ns :
        limsupLiminfExampleSequence n.succ =
          ((n.succ + 2 : ℝ) / (n.succ + 1)) := by
      simp [limsupLiminfExampleSequence, hodd_succ, Nat.succ_eq_add_one]
      ring_nf
    have hupper :
        ∀ y ∈ A, y ≤ limsupLiminfExampleSequence n.succ := by
      intro y hy
      rcases hy with ⟨k, hk, rfl⟩
      by_cases hkodd : Odd k.succ
      · have hkne : k ≠ n := by
          intro hk'
          subst hk'
          exact hodd hkodd
        have hk_ge : n.succ + 1 ≤ k.succ := by
          have hk' : n + 1 ≤ k :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hk hkne.symm)
          exact Nat.succ_le_succ hk'
        have hdiv :
            (1 : ℝ) / k.succ ≤ (1 : ℝ) / (n.succ + 1) :=
          one_div_le_one_div_of_le (by nlinarith) (by exact_mod_cast hk_ge)
        have hxk :
            limsupLiminfExampleSequence k =
              ((k.succ + 1 : ℝ) / k.succ) := by
          simp [limsupLiminfExampleSequence, hkodd]
        have hrepr_k :
            ((k.succ + 1 : ℝ) / k.succ) = 1 + (1 : ℝ) / k.succ := by
          have hne : (k.succ : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
          field_simp [hne]
        have hrepr_n :
            ((n.succ + 2 : ℝ) / (n.succ + 1)) =
              1 + (1 : ℝ) / (n.succ + 1) := by
          have hne : (n.succ + 1 : ℝ) ≠ 0 := by nlinarith
          field_simp [hne]
          ring_nf
        have hfrac :
            ((k.succ + 1 : ℝ) / k.succ) ≤
              ((n.succ + 2 : ℝ) / (n.succ + 1)) := by
          linarith
        simpa [hxk, hx_ns] using hfrac
      · have hxk : limsupLiminfExampleSequence k = 0 := by
          simp [limsupLiminfExampleSequence, hkodd]
        have hnonneg : 0 ≤ limsupLiminfExampleSequence n.succ :=
          (limsupLiminfExampleSequence_bounds n.succ).1
        linarith
    have hsup_le :
        tailSupSequence limsupLiminfExampleSequence n ≤
          limsupLiminfExampleSequence n.succ := by
      have h := csSup_le hnonempty hupper
      simpa [tailSupSequence, A] using h
    have hle_sup :
        limsupLiminfExampleSequence n.succ ≤
          tailSupSequence limsupLiminfExampleSequence n := by
      have hmem : limsupLiminfExampleSequence n.succ ∈ A :=
        ⟨n.succ, Nat.le_succ n, rfl⟩
      have h := le_csSup hBdd hmem
      simpa [tailSupSequence, A] using h
    have hEq :
        tailSupSequence limsupLiminfExampleSequence n =
          limsupLiminfExampleSequence n.succ :=
      le_antisymm hsup_le hle_sup
    have hEq' :
        tailSupSequence limsupLiminfExampleSequence n =
          ((n.succ + 2 : ℝ) / (n.succ + 1)) := by
      simpa [hx_ns] using hEq
    simpa [hodd, hx_ns] using hEq'

/-- The tail supremum sequence in Example 2.3.3 converges to `1`. -/
lemma limsupLiminfExample_tailSup_tendsto_one :
    ConvergesTo (tailSupSequence limsupLiminfExampleSequence) 1 := by
  classical
  let a : RealSequence :=
    fun n =>
      if Odd n.succ then (1 : ℝ) / n.succ else (1 : ℝ) / (n.succ + 1)
  have htail :
      ∀ n, tailSupSequence limsupLiminfExampleSequence n = 1 + a n := by
    intro n
    by_cases hodd : Odd n.succ
    · have hvalue :
        tailSupSequence limsupLiminfExampleSequence n =
          ((n.succ + 1 : ℝ) / n.succ) := by
        have h := limsupLiminfExample_tailSup_formula n
        simpa [hodd] using h
      have hrepr :
          ((n.succ + 1 : ℝ) / n.succ) = 1 + (1 : ℝ) / n.succ := by
        have hne : (n.succ : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        field_simp [hne]
      have ha : a n = (1 : ℝ) / n.succ := by
        simp [a, hodd]
      calc
        tailSupSequence limsupLiminfExampleSequence n =
            ((n.succ + 1 : ℝ) / n.succ) := hvalue
        _ = 1 + (1 : ℝ) / n.succ := hrepr
        _ = 1 + a n := by simp [ha]
    · have hvalue :
        tailSupSequence limsupLiminfExampleSequence n =
          ((n.succ + 2 : ℝ) / (n.succ + 1)) := by
        have h := limsupLiminfExample_tailSup_formula n
        simpa [hodd] using h
      have hrepr :
          ((n.succ + 2 : ℝ) / (n.succ + 1)) =
            1 + (1 : ℝ) / (n.succ + 1) := by
        have hne : (n.succ + 1 : ℝ) ≠ 0 :=
          by exact_mod_cast Nat.succ_ne_zero n.succ
        field_simp [hne]
        ring
      have ha : a n = (1 : ℝ) / (n.succ + 1) := by
        simp [a, hodd]
      calc
        tailSupSequence limsupLiminfExampleSequence n =
            ((n.succ + 2 : ℝ) / (n.succ + 1)) := hvalue
        _ = 1 + (1 : ℝ) / (n.succ + 1) := hrepr
        _ = 1 + a n := by simp [ha]
  have hnonneg : ∀ n, 0 ≤ a n := by
    intro n
    dsimp [a]
    by_cases hodd : Odd n.succ
    · have hpos : 0 < (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hpos' : 0 ≤ (n.succ : ℝ) := le_of_lt hpos
      have h := div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hpos'
      simpa [hodd] using h
    · have hpos : 0 < (n.succ + 1 : ℝ) := by nlinarith
      have hpos' : 0 ≤ (n.succ + 1 : ℝ) := le_of_lt hpos
      have h := div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hpos'
      simpa [hodd] using h
  have hle_one_div :
      ∀ n, a n ≤ (1 : ℝ) / n.succ := by
    intro n
    by_cases hodd : Odd n.succ
    · simp [a, hodd]
    · have hpos : 0 < (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hle : (n.succ : ℝ) ≤ n.succ + 1 := by linarith
      have hdiv :
          (1 : ℝ) / (n.succ + 1) ≤ (1 : ℝ) / n.succ :=
        one_div_le_one_div_of_le hpos hle
      simpa [a, hodd] using hdiv
  have hconv_a_zero : ConvergesTo a 0 := by
    have hconst0 : ConvergesTo (fun _ : ℕ => (0 : ℝ)) 0 :=
      constant_seq_converges 0
    have hinv : ConvergesTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 :=
      inv_nat_converges_to_zero
    have hax : ∀ n, (fun _ : ℕ => (0 : ℝ)) n ≤ a n := by
      intro n
      have := hnonneg n
      linarith
    have hxb :
        ∀ n, a n ≤ (fun n : ℕ => (1 : ℝ) / (n + 1)) n := by
      intro n
      simpa using hle_one_div n
    exact squeeze_converges hax hxb hconst0 hinv
  have hconst1 : ConvergesTo (fun _ : ℕ => (1 : ℝ)) 1 :=
    constant_seq_converges 1
  have hsum : ConvergesTo (fun n => (1 : ℝ) + a n) (1 + 0) :=
    limit_add_of_convergent (x := fun _ => (1 : ℝ))
      (y := a) (l := 1) (m := 0) hconst1 hconv_a_zero
  have hsum' : ConvergesTo (fun n => 1 + a n) 1 := by
    simpa using hsum
  have htail_fun :
      tailSupSequence limsupLiminfExampleSequence = fun n => 1 + a n := by
    funext n
    exact htail n
  simpa [htail_fun] using hsum'

/-- Example 2.3.3, continued: the sequence above has `liminf = 0`, `limsup = 1`
and is divergent. -/
lemma limsupLiminfExample_values :
    liminfSequence limsupLiminfExampleSequence = 0 ∧
      limsupSequence limsupLiminfExampleSequence = 1 ∧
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
    limsup_liminf_properties limsupLiminfExampleSequence hbounded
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
      limsupSequence limsupLiminfExampleSequence = 1 := by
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


/-- Theorem 2.3.4: For a bounded sequence `{x_n}`, there is a subsequence whose
limit equals `limsup_{n → ∞} x_n`, and (possibly another) subsequence whose
limit equals `liminf_{n → ∞} x_n`. -/
theorem subsequence_converging_to_limsup_liminf {x : RealSequence}
    (hx : BoundedSequence x) :
    (∃ s : RealSubsequence x, ConvergesTo (s.asSequence) (limsupSequence x)) ∧
      ∃ s : RealSubsequence x, ConvergesTo (s.asSequence) (liminfSequence x) := by
  obtain ⟨⟨φ, hφ, hsup⟩, ⟨ψ, hψ, hinf⟩⟩ :=
    Real.exists_subsequences_tendsto_limsup_liminf
      ((boundedSequence_iff_isBounded_range x).1 hx)
  constructor
  · exact ⟨⟨φ, hφ⟩, (convergesTo_iff_tendsto _ _).2 hsup⟩
  · exact ⟨⟨ψ, hψ⟩, (convergesTo_iff_tendsto _ _).2 hinf⟩

/-- Proposition 2.3.5: A bounded sequence `{x_n}` converges if and only if its
limit inferior and limit superior coincide. Moreover, when `{x_n}` converges
to `L`, this common value equals `L`. -/
lemma convergent_iff_liminf_eq_limsup {x : RealSequence} (hx : BoundedSequence x) :
    ConvergentSequence x ↔ liminfSequence x = limsupSequence x := by
  have hnative := Real.exists_tendsto_iff_liminf_eq_limsup
    ((boundedSequence_iff_isBounded_range x).1 hx)
  constructor
  · rintro ⟨L, hL⟩
    exact hnative.1 ⟨L, (convergesTo_iff_tendsto _ _).1 hL⟩
  · intro heq
    obtain ⟨L, hL⟩ := hnative.2 heq
    exact ⟨L, (convergesTo_iff_tendsto _ _).2 hL⟩

/-- See Proposition 2.3.5: for a bounded sequence that converges to `L`, the
limit equals both the limit inferior and the limit superior. -/
lemma convergent_limit_eq_limsup_liminf {x : RealSequence} {L : ℝ}
    (hx : BoundedSequence x) (hconv : ConvergesTo x L) :
    liminfSequence x = L ∧ limsupSequence x = L := by
  exact Real.liminf_eq_and_limsup_eq_of_tendsto
    ((boundedSequence_iff_isBounded_range x).1 hx)
    ((convergesTo_iff_tendsto _ _).1 hconv)

/-- Proposition 2.3.6: For a bounded sequence `{x_n}` and any subsequence
`{x_{n_k}}`, the limit inferior of the original sequence bounds below the
subsequence's limit inferior, which in turn does not exceed its limit
superior, and this limit superior is bounded above by the limit superior of
the original sequence. -/
lemma limsup_liminf_subsequence_bounds {x : RealSequence} (hx : BoundedSequence x)
    (s : RealSubsequence x) :
    liminfSequence x ≤ liminfSequence (s.asSequence) ∧
      liminfSequence (s.asSequence) ≤ limsupSequence (s.asSequence) ∧
        limsupSequence (s.asSequence) ≤ limsupSequence x := by
  exact Real.liminf_limsup_subsequence_bounds
    ((boundedSequence_iff_isBounded_range x).1 hx) s.strictlyIncreasing

/-- Theorem 2.3.8 (Bolzano--Weierstrass): Every bounded real sequence
`{x_n}` admits a convergent subsequence `{x_{n_i}}`. -/
theorem bolzanoWeierstrass_real_sequence {x : RealSequence}
    (hx : BoundedSequence x) :
    ∃ s : RealSubsequence x, ConvergentSequence (s.asSequence) := by
  have hB := (boundedSequence_iff_isBounded_range x).1 hx
  obtain ⟨L, _, φ, hφ, hL⟩ := tendsto_subseq_of_bounded hB (fun n => Set.mem_range_self n)
  exact ⟨⟨φ, hφ⟩, L, (convergesTo_iff_tendsto _ _).2 hL⟩

/-- Proposition 2.3.7: A bounded sequence `{x_n}` converges to `x` if and only if
every convergent subsequence `{x_{n_k}}` converges to the same limit `x`. -/
lemma converges_iff_convergent_subsequences_converge
    {x : RealSequence} {l : ℝ} (hx : BoundedSequence x) :
    ConvergesTo x l ↔
      ∀ s : RealSubsequence x,
        ConvergentSequence (s.asSequence) → ConvergesTo (s.asSequence) l := by
  have hB := (boundedSequence_iff_isBounded_range x).1 hx
  rw [convergesTo_iff_tendsto, Real.tendsto_iff_convergent_subsequences_tendsto hB]
  constructor
  · intro h s hs
    apply (convergesTo_iff_tendsto _ _).2
    exact h s.indices s.strictlyIncreasing
      (by rcases hs with ⟨L, hL⟩; exact ⟨L, (convergesTo_iff_tendsto _ _).1 hL⟩)
  · intro h φ hφ hconv
    apply (convergesTo_iff_tendsto _ _).1
    apply h ⟨φ, hφ⟩
    rcases hconv with ⟨L, hL⟩
    exact ⟨L, (convergesTo_iff_tendsto _ _).2 hL⟩

/-- Definition 2.3.9: A real sequence `{x_n}` diverges to `+∞` if for every
`K : ℝ` there exists `M : ℕ` such that `x n > K` for all `n ≥ M`; we then
write `lim_{n → ∞} x_n = ∞`. It diverges to `-∞` if for every `K : ℝ` there
is `M : ℕ` with `x n < K` for all `n ≥ M`, written `lim_{n → ∞} x_n = -∞`. -/
def DivergesToInfinitySequence (x : RealSequence) : Prop :=
  ∀ K : ℝ, ∃ M : ℕ, ∀ n ≥ M, K < x n

/-- A real sequence diverges to negative infinity when its terms eventually
stay below every real threshold. -/
def DivergesToMinusInfinitySequence (x : RealSequence) : Prop :=
  ∀ K : ℝ, ∃ M : ℕ, ∀ n ≥ M, x n < K

/-- The book's notion of divergence to `+∞` agrees with `Filter.Tendsto` to
`Filter.atTop`. -/
lemma divergesToInfinity_iff_tendsto_atTop (x : RealSequence) :
    DivergesToInfinitySequence x ↔
      Filter.Tendsto x Filter.atTop Filter.atTop := by
  constructor
  · intro h
    refine Filter.tendsto_atTop.2 ?_
    intro K
    rcases h K with ⟨M, hM⟩
    refine Filter.eventually_atTop.2 ?_
    refine ⟨M, ?_⟩
    intro n hn
    exact le_of_lt (hM n hn)
  · intro h K
    have h' := Filter.tendsto_atTop.1 h (K + 1)
    rcases Filter.eventually_atTop.1 h' with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro n hn
    have hle : K + 1 ≤ x n := hM n hn
    have hlt : K < K + 1 := by linarith
    exact lt_of_lt_of_le hlt hle

/-- The book's notion of divergence to `-∞` agrees with `Filter.Tendsto` to
`Filter.atBot`. -/
lemma divergesToMinusInfinity_iff_tendsto_atBot (x : RealSequence) :
    DivergesToMinusInfinitySequence x ↔
      Filter.Tendsto x Filter.atTop Filter.atBot := by
  constructor
  · intro h
    refine Filter.tendsto_atBot.2 ?_
    intro K
    rcases h K with ⟨M, hM⟩
    refine Filter.eventually_atTop.2 ?_
    refine ⟨M, ?_⟩
    intro n hn
    exact le_of_lt (hM n hn)
  · intro h K
    have h' := Filter.tendsto_atBot.1 h (K - 1)
    rcases Filter.eventually_atTop.1 h' with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro n hn
    have hle : x n ≤ K - 1 := hM n hn
    have hlt : x n < K := by linarith
    exact hlt

/-- Proposition 2.3.10: A monotone unbounded sequence diverges to an infinite
limit. If `{x_n}` is monotone increasing and unbounded above, then
`lim_{n → ∞} x_n = ∞`; if it is monotone decreasing and unbounded below, then
`lim_{n → ∞} x_n = -∞`. -/
lemma monotone_unbounded_diverges_to_infinity {x : RealSequence}
    (hx : MonotoneIncreasingSequence x) (h_unbounded : ¬ BoundedAboveSequence x) :
    DivergesToInfinitySequence x := by
  apply (divergesToInfinity_iff_tendsto_atTop x).2
  exact Filter.tendsto_atTop_atTop_of_monotone'
    ((monotoneIncreasingSequence_iff_monotone x).1 hx)
    (fun h => h_unbounded ((boundedAboveSequence_iff_bddAbove_range x).2 h))

/-- See Proposition 2.3.10: a monotone decreasing sequence without a lower
bound diverges to `-∞`. -/
lemma monotone_unbounded_diverges_to_minus_infinity {x : RealSequence}
    (hx : MonotoneDecreasingSequence x) (h_unbounded : ¬ BoundedBelowSequence x) :
    DivergesToMinusInfinitySequence x := by
  apply (divergesToMinusInfinity_iff_tendsto_atBot x).2
  exact Filter.tendsto_atTop_atTop_of_monotone' (α := OrderDual ℝ)
    ((monotoneDecreasingSequence_iff_antitone x).1 hx)
    (fun h => h_unbounded ((boundedBelowSequence_iff_bddBelow_range x).2 h))

/- Example 2.3.11: the sequences `n` and `n^2` diverge to `+∞`, while the
sequence `-n` diverges to `-∞`. -/
lemma example_2311_limits :
    DivergesToInfinitySequence (fun n : ℕ => (n : ℝ)) ∧
      DivergesToInfinitySequence (fun n : ℕ => (n : ℝ) ^ 2) ∧
        DivergesToMinusInfinitySequence (fun n : ℕ => - (n : ℝ)) := by
  have hnat :
      Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro K
    obtain ⟨M, hM⟩ := exists_nat_gt K
    refine Filter.eventually_atTop.2 ?_
    refine ⟨M, ?_⟩
    intro n hn
    have hlt : K < (n : ℝ) := by
      have hM' : K < (M : ℝ) := by exact_mod_cast hM
      have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact lt_of_lt_of_le hM' hMn
    exact le_of_lt hlt
  have hsquare :
      Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2)
        Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro K
    obtain ⟨M, hM⟩ := exists_nat_gt (|K| + 1)
    refine Filter.eventually_atTop.2 ?_
    refine ⟨M, ?_⟩
    intro n hn
    have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgt_abs : |K| < (n : ℝ) := by
      have hM' : |K| + 1 < (M : ℝ) := by exact_mod_cast hM
      linarith
    have hgtK : K < (n : ℝ) := lt_of_le_of_lt (le_abs_self K) hgt_abs
    have hone_le : (1 : ℝ) ≤ (n : ℝ) := by
      have hMpos : (1 : ℝ) ≤ (M : ℝ) := by
        have habs : (1 : ℝ) ≤ |K| + 1 := by nlinarith [abs_nonneg K]
        have hM' : |K| + 1 < (M : ℝ) := by exact_mod_cast hM
        linarith
      exact le_trans hMpos hMn
    have hle_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    exact le_trans (le_of_lt hgtK) hle_sq
  have hneg :
      Filter.Tendsto (fun n : ℕ => - (n : ℝ))
        Filter.atTop Filter.atBot := by
    -- compose with neg tending to `atBot`
    exact Filter.tendsto_neg_atTop_atBot.comp hnat
  refine
    ⟨(divergesToInfinity_iff_tendsto_atTop _).2 hnat,
      ⟨(divergesToInfinity_iff_tendsto_atTop _).2 hsquare,
        (divergesToMinusInfinity_iff_tendsto_atBot _).2 hneg⟩⟩

/- Definition 2.3.12: For an unbounded real sequence `{xₙ}`, set
`aₙ = sup { x_k | k ≥ n }` and `bₙ = inf { x_k | k ≥ n }`, where the suprema and
infima are taken in the extended real numbers. The limit superior is
`inf { aₙ : n ∈ ℕ }` and the limit inferior is `sup { bₙ : n ∈ ℕ }`. -/
#check (_root_.tailSupSequenceEReal : RealSequence → ℕ → EReal)

/- Definition 2.3.12: The lower tail infimum in the extended reals. -/
#check (_root_.tailInfSequenceEReal : RealSequence → ℕ → EReal)

/- Definition 2.3.12: The limit superior of a (possibly unbounded) real
sequence, valued in `ℝ∞`. -/
#check (_root_.limsupSequenceEReal : RealSequence → EReal)

/- Definition 2.3.12: The limit inferior of a (possibly unbounded) real
sequence, valued in `ℝ∞`. -/
#check (_root_.liminfSequenceEReal : RealSequence → EReal)

/- The extended-real limsup defined via tail suprema coincides with the
`Filter.limsup` of the sequence viewed in `ℝ∞`. -/
#check (_root_.limsupSequenceEReal_eq_filter_limsup : ∀ x : RealSequence, limsupSequenceEReal x =
      Filter.limsup (fun n => (x n : EReal)) Filter.atTop)

/- The extended-real liminf defined via tail infima coincides with the
`Filter.liminf` of the sequence viewed in `ℝ∞`. -/
#check (_root_.liminfSequenceEReal_eq_filter_liminf : ∀ x : RealSequence, liminfSequenceEReal x =
      Filter.liminf (fun n => (x n : EReal)) Filter.atTop)

/-- Proposition 2.3.13: For an unbounded sequence `{x_n}` with tail suprema
`a_n = sup { x_k | k ≥ n }` and tail infima `b_n = inf { x_k | k ≥ n }`
formed in the extended reals, the sequence `{a_n}` is decreasing and `{b_n}`
is increasing. If every `a_n` is a (finite) real number, then
`limsup_{n → ∞} x_n = lim_{n → ∞} a_n`; if every `b_n` is real, then
`liminf_{n → ∞} x_n = lim_{n → ∞} b_n`. -/
lemma limsup_liminf_unbounded_properties (x : RealSequence)
    (_hx : ¬ BoundedSequence x) :
    Antitone (tailSupSequenceEReal x) ∧
      Monotone (tailInfSequenceEReal x) ∧
        (∀ _hfinite : ∀ n, ∃ r : ℝ, tailSupSequenceEReal x n = (r : EReal),
          ∃ l : EReal,
            Filter.Tendsto (fun n => tailSupSequenceEReal x n)
              Filter.atTop (nhds l) ∧
              limsupSequenceEReal x = l) ∧
        (∀ _hfinite : ∀ n, ∃ r : ℝ, tailInfSequenceEReal x n = (r : EReal),
          ∃ l : EReal,
            Filter.Tendsto (fun n => tailInfSequenceEReal x n)
              Filter.atTop (nhds l) ∧
              liminfSequenceEReal x = l) := by
  exact ⟨Real.tailSupSequenceEReal_antitone x, Real.tailInfSequenceEReal_monotone x,
    fun _ => ⟨limsupSequenceEReal x, Real.tendsto_tailSupSequenceEReal x, rfl⟩,
    fun _ => ⟨liminfSequenceEReal x, Real.tendsto_tailInfSequenceEReal x, rfl⟩⟩

/-- Example 2.3.14: For `xₙ = 0` when `n` is odd and `xₙ = n` when `n` is
even, each tail supremum `aₙ` equals `∞` because even indices keep growing,
while each tail infimum `bₙ` is `0` thanks to the odd indices. Consequently,
`limsup_{n → ∞} xₙ = ∞`, `liminf_{n → ∞} xₙ = 0`, and the sequence is
divergent. -/
def example2314Sequence : RealSequence := fun n => if Even n then (n : ℝ) else 0

lemma example2314_tailSup_tailInf :
    (∀ n, tailSupSequenceEReal example2314Sequence n = (⊤ : EReal)) ∧
      (∀ n, tailInfSequenceEReal example2314Sequence n = (0 : EReal)) := by
  classical
  constructor
  · intro n
    -- use `eq_top_iff_forall_lt`
    have hlt : ∀ r : ℝ, (r : EReal) < tailSupSequenceEReal example2314Sequence n := by
      intro r
      obtain ⟨m, hmr⟩ := exists_nat_gt r
      let k : ℕ := 2 * max m n
      have hk_even : Even k := by
        dsimp [k]
        exact Nat.even_mul.2 (Or.inl (by decide))
      have hk_ge : k ≥ n := by
        dsimp [k]
        have hmax : n ≤ max m n := le_max_right _ _
        have hpos : max m n ≤ 2 * max m n := by nlinarith
        exact le_trans hmax hpos
      have hr_lt_k : r < k := by
        have hm_le_max : m ≤ max m n := le_max_left _ _
        have hmax_le_k : max m n ≤ k := by
          dsimp [k]
          nlinarith
        have hm_le_k_nat : m ≤ k := le_trans hm_le_max hmax_le_k
        have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm_le_k_nat
        exact lt_of_lt_of_le hmr hm_le_k
      have hmem :
          (example2314Sequence k : EReal) ∈
            {y : EReal | ∃ t ≥ n, y = (example2314Sequence t : EReal)} :=
        ⟨k, hk_ge, rfl⟩
      have hk_le :
          (example2314Sequence k : EReal) ≤
            tailSupSequenceEReal example2314Sequence n := by
        have := le_sSup (s := {y : EReal | ∃ t ≥ n, y = (example2314Sequence t : EReal)}) hmem
        simpa [tailSupSequenceEReal] using this
      have hk_val : example2314Sequence k = k := by
        simp [example2314Sequence, hk_even]
      have hr_lt_val : (r : EReal) < (example2314Sequence k : EReal) := by
        have : (r : EReal) < (k : EReal) := by exact_mod_cast hr_lt_k
        simpa [hk_val] using this
      exact lt_of_lt_of_le hr_lt_val hk_le
    exact (EReal.eq_top_iff_forall_lt (tailSupSequenceEReal example2314Sequence n)).2 hlt
  · intro n
    -- every tail contains an odd index giving value `0`, and all values are nonnegative
    have hmem_zero :
        (0 : EReal) ∈ {y : EReal | ∃ k ≥ n, y = (example2314Sequence k : EReal)} := by
      refine ⟨2 * n + 1, ?_, ?_⟩
      · nlinarith
      · have hodd : Odd (2 * n + 1) := ⟨n, by ring⟩
        have hEven : ¬ Even (2 * n + 1) := (Nat.not_even_iff_odd.mpr hodd)
        simp [example2314Sequence, hEven]
    have hLower :
        ∀ y ∈ {y : EReal | ∃ k ≥ n, y = (example2314Sequence k : EReal)}, (0 : EReal) ≤ y := by
      intro y hy
      rcases hy with ⟨k, _, rfl⟩
      by_cases hk : Even k
      · have hk_nonneg : (0 : ℝ) ≤ k := by exact_mod_cast Nat.zero_le k
        have hval : example2314Sequence k = k := by simp [example2314Sequence, hk]
        have hk_nonneg' : (0 : EReal) ≤ (k : ℝ) := by exact_mod_cast hk_nonneg
        convert hk_nonneg' using 1
        simp [hval]
      · simp [example2314Sequence, hk]
    have hle : tailInfSequenceEReal example2314Sequence n ≤ (0 : EReal) := by
      have := sInf_le (s := {y : EReal | ∃ k ≥ n, y = (example2314Sequence k : EReal)}) hmem_zero
      simpa [tailInfSequenceEReal] using this
    have hge : (0 : EReal) ≤ tailInfSequenceEReal example2314Sequence n := by
      have :=
        le_sInf (a := (0 : EReal))
          (by intro y hy; exact hLower y hy)
      simpa [tailInfSequenceEReal] using this
    exact le_antisymm hle hge

lemma example2314_limsup_liminf :
    limsupSequenceEReal example2314Sequence = (⊤ : EReal) ∧
      liminfSequenceEReal example2314Sequence = (0 : EReal) ∧
        ¬ ConvergentSequence example2314Sequence := by
  classical
  have htails := example2314_tailSup_tailInf
  have hsup := htails.1
  have hinf := htails.2
  have hbounded : ¬ BoundedSequence example2314Sequence := by
    intro hB
    rcases hB with ⟨B, hB⟩
    obtain ⟨m, hm⟩ := exists_nat_gt B
    have hB' := hB (2 * m)
    have hEven : Even (2 * m) := Nat.even_mul.2 (Or.inl (by decide))
    have hval : example2314Sequence (2 * m) = (2 * m : ℝ) := by
      simp [example2314Sequence, hEven]
    have hlt : |example2314Sequence (2 * m)| ≤ B := hB'
    have hcontr : ¬ |(2 * m : ℝ)| ≤ B := by
      have hpos : (0 : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast Nat.zero_le (2 * m)
      have habs : |(2 * m : ℝ)| = (2 * m : ℝ) := abs_of_nonneg hpos
      have hm' : (B : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hgt : (2 * m : ℝ) > B := by nlinarith
      simpa [habs] using not_le_of_gt hgt
    exact hcontr (by simpa [hval] using hlt)
  have hlimsup :
      limsupSequenceEReal example2314Sequence = (⊤ : EReal) := by
    have hrange : Set.range (tailSupSequenceEReal example2314Sequence) = {⊤} := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨n, rfl⟩
        simp [hsup n]
      · intro hx
        rcases hx with rfl
        exact ⟨0, by simp [hsup]⟩
    simp [limsupSequenceEReal, hrange]
  have hliminf :
      liminfSequenceEReal example2314Sequence = (0 : EReal) := by
    have hrange : Set.range (tailInfSequenceEReal example2314Sequence) = {0} := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨n, rfl⟩
        simp [hinf n]
      · intro hx
        rcases hx with rfl
        exact ⟨0, by simp [hinf]⟩
    simp [liminfSequenceEReal, hrange]
  have hnotconv : ¬ ConvergentSequence example2314Sequence := by
    intro hconv
    have hbd : BoundedSequence example2314Sequence :=
      convergentSequence_bounded hconv
    exact hbounded hbd
  exact ⟨hlimsup, hliminf, hnotconv⟩

end Section03
end Chap02
