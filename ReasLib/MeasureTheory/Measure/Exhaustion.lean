module

public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

public section

open scoped ENNReal

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

/-- For an infinite sigma-finite measure, there is a strictly increasing subsequence of
`spanningSets μ` whose initial mass and successive mass increases all exceed a prescribed
positive finite threshold. -/
lemma exists_spanningSets_subsequence_measure_add_lt
    (c : ENNReal) (_hc0 : 0 < c) (hc_top : c < ⊤) (hμ_top : μ Set.univ = ⊤) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      c < μ (spanningSets μ (ψ 0)) ∧
      (∀ n, μ (spanningSets μ (ψ n)) + c < μ (spanningSets μ (ψ (n + 1)))) := by
  have hlarge : ∀ r : ENNReal, r < (⊤ : ENNReal) → ∃ n, r < μ (spanningSets μ n) := by
    intro r hr
    have hr_univ : r < μ Set.univ := by simpa [hμ_top] using hr
    rw [← Measure.iSup_restrict_spanningSets (μ := μ) Set.univ] at hr_univ
    rw [lt_iSup_iff] at hr_univ
    rcases hr_univ with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    simpa [Measure.restrict_apply, measurableSet_spanningSets, Set.inter_univ] using hn
  have hnext :
      ∀ N : ℕ, ∃ n, N < n ∧ μ (spanningSets μ N) + c < μ (spanningSets μ n) := by
    intro N
    have htarget : μ (spanningSets μ N) + c < (⊤ : ENNReal) := by
      exact ENNReal.add_lt_top.2 ⟨measure_spanningSets_lt_top μ N, hc_top⟩
    rcases hlarge (μ (spanningSets μ N) + c) htarget with ⟨n, hn⟩
    have hgt : N < n := by
      by_contra hnot
      have hle : n ≤ N := Nat.not_lt.mp hnot
      have hmono : μ (spanningSets μ n) ≤ μ (spanningSets μ N) :=
        measure_mono (monotone_spanningSets μ hle)
      exact (not_lt_of_ge (hmono.trans (le_add_of_nonneg_right bot_le))) hn
    exact ⟨n, hgt, hn⟩
  choose φ hφgt hφmeasure using hnext
  let ψ : ℕ → ℕ := Nat.rec (φ 0) fun _ m => φ m
  have hψsucc : ∀ n, ψ n < ψ (n + 1) := by
    intro n
    -- Each recursive application of `φ` jumps strictly forward.
    simpa [ψ] using hφgt (ψ n)
  have hψmono : StrictMono ψ := strictMono_nat_of_lt_succ hψsucc
  have hψzero_aux : μ (spanningSets μ 0) + c < μ (spanningSets μ (ψ 0)) := by
    -- The initial chosen index already satisfies the same jump estimate.
    simpa [ψ] using hφmeasure 0
  have hψzero : c < μ (spanningSets μ (ψ 0)) := by
    have hbase : c ≤ μ (spanningSets μ 0) + c := le_add_of_nonneg_left bot_le
    exact lt_of_le_of_lt hbase hψzero_aux
  refine ⟨ψ, hψmono, hψzero, ?_⟩
  intro n
  -- Reapplying the same jump estimate at the previously chosen index gives the
  -- inductive growth along the subsequence.
  simpa [ψ] using hφmeasure (ψ n)

/-- An infinite sigma-finite measure admits an increasing measurable exhaustion of the whole space
whose pairwise disjoint increments have finite mass strictly above a prescribed positive finite
threshold. -/
lemma exists_exhaustion_lt_measure_disjointed
    (c : ℝ≥0∞) (hc0 : 0 < c) (hc_top : c < ⊤) (hμ_top : μ Set.univ = ⊤) :
    ∃ F : ℕ → Set Ω, Monotone F ∧
      (∀ n, MeasurableSet (F n)) ∧
      ((⋃ n, F n) = Set.univ) ∧
      Pairwise (fun i j ↦ Disjoint (disjointed F i) (disjointed F j)) ∧
      (∀ n, c < μ (disjointed F n)) ∧
      (∀ n, μ (disjointed F n) < ⊤) := by
  obtain ⟨ψ, hψmono, hψzero, hψstep⟩ :=
    exists_spanningSets_subsequence_measure_add_lt (μ := μ) c hc0 hc_top hμ_top
  let F : ℕ → Set Ω := fun n ↦ spanningSets μ (ψ n)
  have hFmono : Monotone F := by
    intro m n hmn
    exact monotone_spanningSets μ (hψmono.monotone hmn)
  have hFmeas : ∀ n, MeasurableSet (F n) := by
    intro n
    simpa [F] using measurableSet_spanningSets (μ := μ) (i := ψ n)
  have hFuniv : (⋃ n, F n) = Set.univ := by
    ext x
    constructor
    · intro hx
      simp
    · intro hx
      rw [← iUnion_spanningSets (μ := μ)] at hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      exact (monotone_spanningSets μ (hψmono.id_le n)) hn
  have hFpairwise : Pairwise (fun i j ↦ Disjoint (disjointed F i) (disjointed F j)) :=
    disjoint_disjointed F
  have hFfinite : ∀ n, μ (disjointed F n) < ⊤ := by
    intro n
    have htop : μ (F n) < ⊤ := by
      simpa [F] using measure_spanningSets_lt_top μ (ψ n)
    exact (measure_mono (disjointed_subset F n)).trans_lt htop
  have hFlarge : ∀ n, c < μ (disjointed F n) := by
    intro n
    cases n with
    | zero =>
        -- The first disjoint block is the first chosen spanning set itself.
        simpa [F] using hψzero
    | succ n =>
        have hdisj : Disjoint (disjointed F (n + 1)) (F n) := by
          rw [show disjointed F n.succ = F n.succ \ F n by
            simpa using hFmono.disjointed_succ (i := n) (by exact not_isMax n)]
          refine Set.disjoint_left.2 ?_
          intro x hx hx'
          exact hx.2 hx'
        have hsplit : μ (F (n + 1)) = μ (disjointed F (n + 1)) + μ (F n) := by
          -- Splitting the next exhaustion stage into its new disjoint block and the previous stage
          -- turns the growth estimate into a lower bound on the block measure.
          have hsup : disjointed F (n + 1) ∪ F n = F (n + 1) := by
            simpa [Nat.succ_eq_add_one] using hFmono.disjointed_succ_sup n
          rw [← hsup, measure_union hdisj (hFmeas n)]
        have hstep : μ (F n) + c < μ (F (n + 1)) := by
          simpa [F] using hψstep n
        have hnot_le : ¬ μ (disjointed F (n + 1)) ≤ c := by
          intro hle
          have : μ (F (n + 1)) ≤ μ (F n) + c := by
            calc
              μ (F (n + 1)) = μ (disjointed F (n + 1)) + μ (F n) := hsplit
              _ ≤ μ (F n) + c := by
                simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hle (μ (F n))
          exact (not_lt_of_ge this) hstep
        exact lt_of_not_ge hnot_le
  exact ⟨F, hFmono, hFmeas, hFuniv, hFpairwise, hFlarge, hFfinite⟩

/-- For an infinite sigma-finite measure, the finite spanning sets admit a strictly increasing
subsequence with initial mass greater than one and successive masses growing by more than one. -/
lemma exists_spanningSets_subsequence_measure_add_one_lt (hμ : ¬ IsFiniteMeasure μ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      1 < μ (spanningSets μ (ψ 0)) ∧
      (∀ n, μ (spanningSets μ (ψ n)) + 1 < μ (spanningSets μ (ψ (n + 1)))) := by
  exact exists_spanningSets_subsequence_measure_add_lt 1 zero_lt_one (by simp)
    (not_isFiniteMeasure_iff.mp hμ)

/-- An infinite sigma-finite measure admits an increasing measurable exhaustion of the whole space
whose pairwise disjoint increments all have finite measure strictly greater than one. -/
lemma exists_exhaustion_one_lt_measure_disjointed (hμ : ¬ IsFiniteMeasure μ) :
    ∃ F : ℕ → Set Ω, Monotone F ∧
      (∀ n, MeasurableSet (F n)) ∧
      ((⋃ n, F n) = Set.univ) ∧
      Pairwise (fun i j ↦ Disjoint (disjointed F i) (disjointed F j)) ∧
      (∀ n, 1 < μ (disjointed F n)) ∧
      (∀ n, μ (disjointed F n) < ⊤) := by
  exact exists_exhaustion_lt_measure_disjointed 1 zero_lt_one (by simp)
    (not_isFiniteMeasure_iff.mp hμ)

/-- An infinite sigma-finite measure admits countably many pairwise disjoint measurable sets of
finite mass, each with mass at least a prescribed positive finite threshold. -/
lemma exists_pairwiseDisjoint_large_finite_blocks_of_sigmaFinite
    (c : ENNReal) (hc0 : 0 < c) (hc_top : c < ⊤) (hμ_top : μ Set.univ = ⊤) :
    ∃ s : ℕ → Set Ω, Pairwise (fun i j ↦ Disjoint (s i) (s j)) ∧ (∀ n, MeasurableSet (s n)) ∧
      (∀ n, c ≤ μ (s n)) ∧ (∀ n, μ (s n) < ⊤) := by
  obtain ⟨F, _, hFmeas, _, hdisj, hlarge, hfinite⟩ :=
    exists_exhaustion_lt_measure_disjointed c hc0 hc_top hμ_top
  exact ⟨disjointed F, hdisj, MeasurableSet.disjointed hFmeas, fun n ↦ (hlarge n).le, hfinite⟩

end MeasureTheory
