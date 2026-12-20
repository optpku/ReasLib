/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.TotalVariation.Coupling
public import ReasLib.Probability.Kernel.InvariantDistributions
public import ReasLib.Probability.Kernel.MeasureComp
public import ReasLib.Probability.Kernel.Period.Irreducible
public import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.TFAE

/-!
# Total variation convergence of irreducible Markov kernels

For a discrete Markov kernel irreducible with respect to counting
measure and admitting an invariant probability distribution, aperiodicity
is equivalent to convergence to that distribution in total variation.
The module proves equivalent formulations for convergence from some
state, from every state, and from every initial probability law.
The forward implication uses a coupling that keeps the two coordinates
together after they meet.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 18.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal ProbabilityTheory Topology

noncomputable section

namespace ProbabilityTheory.Kernel

universe u

variable {E : Type u} [MeasurableSpace E]

private theorem totalVariation_nonneg (μ π : ProbabilityMeasure E) :
    0 ≤ totalVariationDistance μ π := by
  simpa using measureReal_sub_le_totalVariationDistance μ π MeasurableSet.empty

/-- A measurable projection that intertwines two kernels also intertwines their powers. -/
private theorem projection_comp_pow (κ : Kernel E E) {p : E × E → E} (hp : Measurable p)
    {Q : Kernel (E × E) (E × E)}
    (hQ : deterministic p hp ∘ₖ Q = κ ∘ₖ deterministic p hp) (n : ℕ) :
    deterministic p hp ∘ₖ (Q ^ n) = (κ ^ n) ∘ₖ deterministic p hp := by
  induction n with
  | zero => simp [show (1 : Kernel E E) = Kernel.id from rfl,
      show (1 : Kernel (E × E) (E × E)) = Kernel.id from rfl]
  | succ n ih =>
    calc
      deterministic p hp ∘ₖ (Q ^ (n + 1))
          = (deterministic p hp ∘ₖ (Q ^ n)) ∘ₖ Q := by
            rw [pow_succ]
            exact (comp_assoc _ _ _).symm
      _ = (κ ^ n) ∘ₖ (deterministic p hp ∘ₖ Q) := by rw [ih, comp_assoc]
      _ = (κ ^ (n + 1)) ∘ₖ deterministic p hp := by
        rw [hQ, ← comp_assoc, pow_succ]
        rfl

variable [DiscreteMeasurableSpace E]
variable (κ : Kernel E E) [IsMarkovKernel κ]
variable [IsIrreducible (Measure.count : Measure E) κ]

/-- For an aperiodic Markov kernel on a discrete measurable space, irreducibility with respect to
counting measure and invariance of `π` imply total variation convergence to `π` from every
initial probability law. -/
theorem tendsto_totalVariation_of_aperiodic (π : ProbabilityMeasure E)
    (hπ : Invariant κ (π : Measure E)) (haper : IsAperiodic κ) (μ : ProbabilityMeasure E) :
    Tendsto (fun n : ℕ ↦ totalVariationDistance ((κ ^ n).compProbabilityMeasure μ) π)
      atTop (𝓝 0) := by
  classical
  have : Countable E := countable_of_count_irreducible κ
  have : Nonempty E := π.nonempty
  let R := κ ∥ₖ κ
  let S : Kernel (E × E) (E × E) := (copy E ∘ₖ κ) ∘ₖ deterministic Prod.fst measurable_fst
  let Q := piecewise (measurableSet_diagonal (α := E)) S R
  let D : Set (E × E) := univ \ diagonal E
  have hD : MeasurableSet D := MeasurableSet.univ.diff measurableSet_diagonal
  have hS (a : E × E) : S a = (copy E ∘ₖ κ) a.1 := by
    simp only [S, comp_deterministic_eq_comap, comap_apply]
  have hQdiag (x : E) : Q (x, x) = (copy E ∘ₖ κ) x := by
    simpa [Q, piecewise_apply, mem_diagonal] using hS (x, x)
  have hQoff (a : E × E) (ha : a ∈ D) : Q a = R a := by
    have h : a ∉ diagonal E := ha.2
    simp [Q, piecewise_apply, h]
  have hproj {p : E × E → E} (hp : Measurable p) (hpdiag : ∀ x, p (x, x) = x)
      (hpR : ∀ a, (R a).map p = κ (p a)) :
      deterministic p hp ∘ₖ Q = κ ∘ₖ deterministic p hp := by
    rw [deterministic_comp_eq_map, comp_deterministic_eq_comap]
    ext a B hB
    rw [map_apply _ hp, comap_apply]
    rcases a with ⟨x, y⟩
    by_cases hxy : x = y
    · subst y
      rw [hQdiag, hpdiag]
      have hc : deterministic p hp ∘ₖ copy E = (Kernel.id : Kernel E E) := by
        rw [copy, deterministic_comp_deterministic, Kernel.id]
        congr 1
        exact funext hpdiag
      have hmap : map (copy E ∘ₖ κ) p = κ := by
        rw [← deterministic_comp_eq_map hp, ← comp_assoc, hc, id_comp]
      simpa only [map_apply _ hp] using congrArg (fun η : Kernel E E ↦ η x B) hmap
    · rw [hQoff _ (by simp [D, hxy]), hpR]
  have hfst := hproj measurable_fst (fun _ ↦ rfl) (fun a ↦ by
    rw [show R a = (κ a.1).prod (κ a.2) from parallelComp_apply κ κ a]
    simp)
  have hsnd := hproj measurable_snd (fun _ ↦ rfl) (fun a ↦ by
    rw [show R a = (κ a.1).prod (κ a.2) from parallelComp_apply κ κ a]
    simp)
  let ρ : Measure (E × E) := (π : Measure E).prod (π : Measure E)
  have hρ : R ∘ₘ ρ = ρ := by
    change (κ ∥ₖ κ) ∘ₘ ((π : Measure E).prod (π : Measure E)) = _
    rw [← show (Kernel.id ∥ₖ κ) ∘ₖ (κ ∥ₖ Kernel.id) = κ ∥ₖ κ by
      rw [parallelComp_comp_parallelComp, id_comp, comp_id],
      ← Measure.comp_assoc, ← Measure.prod_comp_left, hπ.def,
      ← Measure.prod_comp_right, hπ.def]
  have hρpos (a : E × E) : 0 < ρ {a} := by
    rcases a with ⟨x, y⟩
    change 0 < ((π : Measure E).prod (π : Measure E)) {(x, y)}
    rw [← singleton_prod_singleton, Measure.prod_prod]
    exact ENNReal.mul_pos (hπ.apply_singleton_pos x).ne' (hπ.apply_singleton_pos y).ne'
  have hreach (a b : E × E) : ∃ n : ℕ, 0 < (R ^ n) a {b} := by
    have hlarge (x y : E) : ∃ N : ℕ, ∀ n ≥ N, 0 < (κ ^ n) x {y} := by
      obtain ⟨r, hr, N, hN⟩ := exists_eventual_period_residue (κ := κ) x y
      rw [haper x] at hr
      have hr0 : r = 0 := Nat.lt_one_iff.mp hr
      exact ⟨N, fun n hn ↦
        (mem_positiveTransitionStepSet_iff κ x y n).1 (by
          simpa [haper x, hr0] using hN n hn)⟩
    have hpow (n : ℕ) : R ^ n = (κ ^ n) ∥ₖ (κ ^ n) := by
      induction n with
      | zero => exact id_parallelComp_id.symm
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        exact parallelComp_comp_parallelComp
    obtain ⟨N₁, h₁⟩ := hlarge a.1 b.1
    obtain ⟨N₂, h₂⟩ := hlarge a.2 b.2
    let n := max N₁ N₂
    refine ⟨n, ?_⟩
    rcases b with ⟨x, y⟩
    rw [hpow, ← singleton_prod_singleton, parallelComp_apply_prod]
    exact ENNReal.mul_pos (h₁ n (le_max_left _ _)).ne' (h₂ n (le_max_right _ _)).ne'
  let g (n : ℕ) (a : E × E) := (Q ^ n) a D
  have hgm (n : ℕ) : Measurable (g n) := (Q ^ n).measurable_coe hD
  have hg_le (n : ℕ) (a : E × E) : g n a ≤ 1 := by
    simpa using (measure_mono (Set.subset_univ D) : (Q ^ n) a D ≤ (Q ^ n) a univ)
  have hg_succ (n : ℕ) (a : E × E) : g (n + 1) a = ∫⁻ b, g n b ∂Q a := by
    change (Q ^ (n + 1)) a D = _
    rw [pow_succ]
    exact comp_apply' _ _ _ hD
  have hg_diag (n : ℕ) (x : E) : g n (x, x) = 0 := by
    induction n generalizing x with
    | zero =>
      change (Kernel.id : Kernel (E × E) (E × E)) (x, x) D = 0
      simp [id_apply, Measure.dirac_apply' _ hD, D]
    | succ n ih =>
      rw [hg_succ, hQdiag, lintegral_comp _ _ _ (hgm n)]
      simp_rw [copy_apply, lintegral_dirac' _ (hgm n), ih, lintegral_zero]
  have hg_anti : Antitone g := by
    apply antitone_nat_of_succ_le
    intro n
    induction n with
    | zero =>
      intro a
      by_cases ha : a ∈ D
      · apply (hg_le 1 a).trans
        change 1 ≤ (Kernel.id : Kernel (E × E) (E × E)) a D
        simp [id_apply, Measure.dirac_apply' _ hD, ha]
      · rcases a with ⟨x, y⟩
        have he : x = y := by simpa [D, mem_diagonal] using ha
        subst y
        simp [hg_diag]
    | succ n ih =>
      intro a
      rw [hg_succ (n + 1), hg_succ n]
      exact lintegral_mono ih
  let f (a : E × E) := ⨅ n, g n a
  have hfm : Measurable f := .iInf hgm
  have hf_le (a : E × E) : f a ≤ 1 := (iInf_le (g · a) 0).trans (hg_le 0 a)
  have hf_diag (x : E) : f (x, x) = 0 := by simp [f, hg_diag]
  have hfinite (ν : Measure (E × E)) [IsProbabilityMeasure ν]
      (k : E × E → ℝ≥0∞) (hk : ∀ a, k a ≤ 1) : (∫⁻ a, k a ∂ν) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      ∫⁻ a, k a ∂ν ≤ ∫⁻ _a, (1 : ℝ≥0∞) ∂ν := lintegral_mono hk
      _ = 1 := by simp
  have hQf (a : E × E) : (∫⁻ b, f b ∂Q a) = f a := by
    change (∫⁻ b, ⨅ n, g n b ∂Q a) = _
    rw [lintegral_iInf hgm hg_anti (hfinite (Q a) (g 0) (hg_le 0))]
    simp only [← hg_succ]
    apply le_antisymm
    · apply le_iInf
      intro n
      exact (iInf_le (fun j ↦ g (j + 1) a) n).trans (hg_anti n.le_succ a)
    · exact le_iInf fun n ↦ iInf_le (g · a) (n + 1)
  let Rf (a : E × E) := ∫⁻ b, f b ∂R a
  have hRfm : Measurable Rf := hfm.lintegral_kernel
  have hf_Rf (a : E × E) : f a ≤ Rf a := by
    by_cases ha : a ∈ D
    · rw [← hQf a, hQoff a ha]
    · rcases a with ⟨x, y⟩
      have he : x = y := by simpa [D, mem_diagonal] using ha
      subst y
      rw [hf_diag]
      exact bot_le
  have hInt : (∫⁻ a, Rf a ∂ρ) = ∫⁻ a, f a ∂ρ := by
    change (∫⁻ a, ∫⁻ b, f b ∂R a ∂ρ) = _
    rw [← Measure.lintegral_bind R.aemeasurable hfm.aemeasurable, hρ]
  have hAE : f =ᵐ[ρ] Rf :=
    ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ hf_Rf) (hfinite ρ f hf_le)
      hRfm.aemeasurable hInt.le
  have hRf (a : E × E) : Rf a = f a :=
    ((ae_iff_of_countable.mp hAE) a (hρpos a).ne').symm
  have hRpow (n : ℕ) (a : E × E) : (∫⁻ b, f b ∂(R ^ n) a) = f a := by
    induction n generalizing a with
    | zero =>
      change (∫⁻ b, f b ∂(Kernel.id : Kernel (E × E) (E × E)) a) = f a
      rw [id_apply, lintegral_dirac' _ hfm]
    | succ n ih =>
      rw [pow_succ, show R ^ n * R = (R ^ n) ∘ₖ R from rfl,
        lintegral_comp _ _ _ hfm]
      simp_rw [ih]
      exact hRf a
  obtain ⟨x⟩ := π.nonempty
  have hf_zero (a : E × E) : f a = 0 := by
    obtain ⟨n, hn⟩ := hreach (x, x) a
    have hterm : f a * (R ^ n) (x, x) {a} ≤ 0 := calc
      f a * (R ^ n) (x, x) {a}
          = ∫⁻ b in ({a} : Set (E × E)), f b ∂(R ^ n) (x, x) := by
              rw [lintegral_singleton]
      _ ≤ ∫⁻ b, f b ∂(R ^ n) (x, x) := by
        simpa only [Measure.restrict_univ] using
          lintegral_mono_set (f := f) (Set.subset_univ ({a} : Set (E × E)))
      _ = 0 := (hRpow n (x, x)).trans (hf_diag x)
    by_contra h
    exact (not_lt_of_ge hterm) (ENNReal.mul_pos h hn.ne')
  let law (n : ℕ) := (Q ^ n).compProbabilityMeasure (μ.prod π)
  have hcpl (n : ℕ) : IsCoupling (law n) ((κ ^ n).compProbabilityMeasure μ) π := by
    constructor
    · change (((Q ^ n) ∘ₘ ((μ.prod π : ProbabilityMeasure (E × E)) : Measure (E × E))).map
        Prod.fst) = (κ ^ n) ∘ₘ (μ : Measure E)
      rw [← Measure.deterministic_comp_eq_map measurable_fst, Measure.comp_assoc,
        projection_comp_pow κ measurable_fst hfst, ← Measure.comp_assoc,
        Measure.deterministic_comp_eq_map measurable_fst]
      simp
    · change (((Q ^ n) ∘ₘ ((μ.prod π : ProbabilityMeasure (E × E)) : Measure (E × E))).map
        Prod.snd) = (π : Measure E)
      rw [← Measure.deterministic_comp_eq_map measurable_snd, Measure.comp_assoc,
        projection_comp_pow κ measurable_snd hsnd, ← Measure.comp_assoc,
        Measure.deterministic_comp_eq_map measurable_snd]
      simpa using (hπ.pow n).def
  let ν : Measure (E × E) := (μ.prod π : ProbabilityMeasure (E × E))
  have hmass (n : ℕ) : (law n : Measure (E × E)) D = ∫⁻ a, g n a ∂ν :=
    Measure.bind_kernel_apply _ _ hD
  have hAnti : Antitone (fun n ↦ ∫⁻ a, g n a ∂ν) :=
    fun _ _ h ↦ lintegral_mono (hg_anti h)
  have hlim : Tendsto (fun n ↦ (law n : Measure (E × E)) D) atTop (𝓝 0) := by
    simp only [hmass]
    have hi : (⨅ n, ∫⁻ a, g n a ∂ν) = 0 := by
      rw [← lintegral_iInf hgm hg_anti (hfinite ν (g 0) (hg_le 0))]
      change (∫⁻ a, f a ∂ν) = 0
      simp only [hf_zero, lintegral_zero]
    simpa only [hi] using tendsto_atTop_iInf hAnti
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim)
    (fun n ↦ totalVariation_nonneg _ _) (fun n ↦
      totalVariationDistance_le_couplingOffDiagonal _ _ (hcpl n))

/-- For a Markov kernel on a discrete measurable space, irreducible with respect to counting
measure and with invariant probability law `π`, aperiodicity is equivalent to total variation
convergence to `π` from every state, from some state, and from every initial probability law.
Starting from a state means starting with its Dirac probability law. -/
theorem aperiodic_tfae_tendsto_totalVariation (π : ProbabilityMeasure E)
    (hπ : Invariant κ (π : Measure E)) :
    List.TFAE
      [IsAperiodic κ,
        ∀ x : E, Tendsto
          (fun n : ℕ ↦ totalVariationDistance ((κ ^ n).compProbabilityMeasure (diracProba x)) π)
          atTop (𝓝 0),
        ∃ x : E, Tendsto
          (fun n : ℕ ↦ totalVariationDistance ((κ ^ n).compProbabilityMeasure (diracProba x)) π)
          atTop (𝓝 0),
        ∀ μ : ProbabilityMeasure E, Tendsto
          (fun n : ℕ ↦ totalVariationDistance ((κ ^ n).compProbabilityMeasure μ) π)
          atTop (𝓝 0)] := by
  tfae_have 1 → 4 := fun h μ ↦ tendsto_totalVariation_of_aperiodic κ π hπ h μ
  tfae_have 4 → 2 := fun h x ↦ h (diracProba x)
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨x⟩ := π.nonempty
    exact ⟨x, h x⟩
  tfae_have 3 → 1 := by
    rintro ⟨x, hx⟩
    have hpos : 0 < (π : Measure E).real {x} :=
      ENNReal.toReal_pos (hπ.apply_singleton_pos x).ne' (measure_ne_top _ _)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx ((π : Measure E).real {x} / 2) (by linarith)
    have hreturn (n : ℕ) (hn : N ≤ n) : n ∈ positiveTransitionStepSet κ x x := by
      apply (mem_positiveTransitionStepSet_iff κ x x n).2
      by_contra! hzero
      let μn := (κ ^ n).compProbabilityMeasure (diracProba x)
      have hrow : (μn : Measure E) = (κ ^ n) x :=
        Measure.dirac_bind (κ ^ n).measurable x
      have hmass : (μn : Measure E).real {x} = 0 := by
        rw [hrow, measureReal_def, le_antisymm hzero bot_le, ENNReal.toReal_zero]
      have hgap := measureReal_sub_le_totalVariationDistance μn π (measurableSet_singleton x)
      rw [hmass, sub_zero] at hgap
      have hsmall : totalVariationDistance μn π < (π : Measure E).real {x} / 2 := by
        simpa [μn, Real.dist_eq, abs_of_nonneg (totalVariation_nonneg μn π)] using hN n hn
      linarith
    have hd := statePeriod_dvd_of_mem_positiveTransitionStepSet κ x (hreturn N le_rfl)
    have hd' := statePeriod_dvd_of_mem_positiveTransitionStepSet κ x (hreturn (N + 1) N.le_succ)
    have hone : statePeriod κ x ∣ 1 := (Nat.dvd_add_iff_right hd).2 hd'
    intro y
    exact (statePeriod_eq κ y x).trans (Nat.dvd_one.mp hone)
  tfae_finish

end ProbabilityTheory.Kernel
