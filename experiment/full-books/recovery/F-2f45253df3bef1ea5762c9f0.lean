import Lean
import Mathlib
import Analysis2_Tao_2022.Chap03.section06
import ReasLib.MeasureTheory.Integral.UniformConvergence
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_2f45253df3bef1ea5762c9f0



open scoped Topology
open scoped Interval

section Chap03
section Section06

                                                                                                    

lemma recovered_0
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ x ∈ Set.uIoc a b, ‖fseq n x - f x‖ ≤ ε := by
  intro ε hε
  have h := (Metric.tendstoUniformlyOn_iff).1 h_unif ε hε
  refine h.mono ?_
  intro n hn x hx
  have hx' : x ∈ Set.Icc a b := by
    have hx'' : x ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hx
    simpa [Set.uIcc_of_lt hab] using hx''
  have hdist : dist (f x) (fseq n x) < ε := hn x hx'
  have hdist' : ‖fseq n x - f x‖ < ε := by
    simpa [dist_eq_norm, norm_sub_rev] using hdist
  exact le_of_lt hdist'

/-  Helper for Theorem 3.6: almost everywhere pointwise convergence on `Set.uIoc`. -/

#print axioms recovered_0
alias «helperForTheorem_3_6_eventually_norm_sub_le_on_uIoc» := recovered_0

lemma recovered_1
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.uIoc a b)),
      Filter.Tendsto (fun n => fseq n x) Filter.atTop (𝓝 (f x)) := by
  have hforall :
      ∀ x ∈ Set.uIoc a b, Filter.Tendsto (fun n => fseq n x) Filter.atTop (𝓝 (f x)) := by
    intro x hx
    have hx' : x ∈ Set.Icc a b := by
      have hx'' : x ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hx
      simpa [Set.uIcc_of_lt hab] using hx''
    exact h_unif.tendsto_at hx'
  exact
    MeasureTheory.ae_restrict_of_forall_mem (μ := MeasureTheory.volume) (s := Set.uIoc a b)
      measurableSet_uIoc hforall

/-  Helper for Theorem 3.6: the uniform limit is interval integrable. -/

#print axioms recovered_1
alias «helperForTheorem_3_6_ae_tendsto_on_uIoc» := recovered_1

lemma recovered_2
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable f (μ := MeasureTheory.volume) a b := by
  first
  | exact _root_.IntervalIntegrable.of_tendstoUniformlyOn_Icc
  | exact _root_.IntervalIntegrable.of_tendstoUniformlyOn_Icc (a := a) (b := b) (hab := hab) (fseq := fseq) (f := f) (h_integrable := h_integrable) (h_unif := h_unif)
  | solve | apply _root_.IntervalIntegrable.of_tendstoUniformlyOn_Icc <;> assumption
  | solve | symm; apply _root_.IntervalIntegrable.of_tendstoUniformlyOn_Icc <;> assumption

#print axioms recovered_2
alias «helperForTheorem_3_6_intervalIntegrable_limit» := recovered_2

lemma recovered_3
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b))
    (hf_int : IntervalIntegrable f (μ := MeasureTheory.volume) a b) :
    Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
      (𝓝 (∫ x in a..b, f x)) := by
  first
  | exact _root_.intervalIntegral.tendsto_integral_of_tendstoUniformlyOn_Icc
  | exact _root_.intervalIntegral.tendsto_integral_of_tendstoUniformlyOn_Icc (a := a) (b := b) (hab := hab) (fseq := fseq) (f := f) (h_integrable := h_integrable) (h_unif := h_unif) (hf_int := hf_int)
  | solve | apply _root_.intervalIntegral.tendsto_integral_of_tendstoUniformlyOn_Icc <;> assumption
  | solve | symm; apply _root_.intervalIntegral.tendsto_integral_of_tendstoUniformlyOn_Icc <;> assumption

#print axioms recovered_3
alias «helperForTheorem_3_6_tendsto_intervalIntegral» := recovered_3

theorem recovered_4
    {a b : ℝ} (_hab : a < b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable f (μ := MeasureTheory.volume) a b ∧
      Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
        (𝓝 (∫ x in a..b, f x)) := by
  first
  | exact _root_.uniformLimit_intervalIntegral
  | exact _root_.uniformLimit_intervalIntegral (a := a) (b := b) (_hab := _hab) (fseq := fseq) (f := f) (h_integrable := h_integrable) (h_unif := h_unif)
  | solve | apply _root_.uniformLimit_intervalIntegral <;> assumption
  | solve | symm; apply _root_.uniformLimit_intervalIntegral <;> assumption

#print axioms recovered_4
alias «uniformLimit_intervalIntegral» := recovered_4

theorem recovered_5
    {a b : ℝ} (_hab : a ≤ b) {fseq : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif : TendstoUniformlyOn fseq f Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable f (μ := MeasureTheory.volume) a b ∧
      Filter.Tendsto (fun n => ∫ x in a..b, fseq n x) Filter.atTop
        (𝓝 (∫ x in a..b, f x)) := by
  first
  | exact _root_.intervalIntegral.integrable_and_tendsto_integral_of_tendstoUniformlyOn_Icc
  | exact _root_.intervalIntegral.integrable_and_tendsto_integral_of_tendstoUniformlyOn_Icc (a := a) (b := b) (_hab := _hab) (fseq := fseq) (f := f) (h_integrable := h_integrable) (h_unif := h_unif)
  | solve | apply _root_.intervalIntegral.integrable_and_tendsto_integral_of_tendstoUniformlyOn_Icc <;> assumption
  | solve | symm; apply _root_.intervalIntegral.integrable_and_tendsto_integral_of_tendstoUniformlyOn_Icc <;> assumption

#print axioms recovered_5
alias «uniformLimit_intervalIntegral_interchange» := recovered_5

lemma recovered_6
    {a b : ℝ} {fseq : ℕ → ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b) :
    ∀ n,
      IntervalIntegrable
        (fun x => (Finset.range n).sum (fun i => fseq i x))
        (μ := MeasureTheory.volume) a b := by
  intro n
  have h :
      ∀ i ∈ Finset.range n,
        IntervalIntegrable (fseq i) (μ := MeasureTheory.volume) a b := by
    intro i _hi
    exact h_integrable i
  have hsum :
      IntervalIntegrable (∑ i ∈ Finset.range n, fseq i)
        (μ := MeasureTheory.volume) a b :=
    IntervalIntegrable.sum (s := Finset.range n) (f := fseq) h
  simpa [Finset.sum_fn] using hsum

/-  Helper for Theorem 3.8: interval integral of a partial sum is the sum of integrals. -/

#print axioms recovered_6
alias «helperForTheorem_3_8_intervalIntegrable_partialSums» := recovered_6

lemma recovered_7
    {a b : ℝ} {fseq : ℕ → ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b) :
    ∀ n,
      (∫ x in a..b, (Finset.range n).sum (fun i => fseq i x)) =
        (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x) := by
  intro n
  have h :
      ∀ i ∈ Finset.range n,
        IntervalIntegrable (fseq i) (μ := MeasureTheory.volume) a b := by
    intro i _hi
    exact h_integrable i
  have hsum :
      (∫ x in a..b, ∑ i ∈ Finset.range n, fseq i x) =
        ∑ i ∈ Finset.range n, ∫ x in a..b, fseq i x := by
    simpa using
      (intervalIntegral.integral_finset_sum (μ := MeasureTheory.volume) (a := a) (b := b)
        (s := Finset.range n) (f := fseq) h)
  simpa using hsum

/-  Helper for Theorem 3.8: rewrite `Tendsto` after identifying two sequences. -/

#print axioms recovered_7
alias «helperForTheorem_3_8_intervalIntegral_partialSums» := recovered_7

lemma recovered_8
    {a b : ℝ} {fseq : ℕ → ℝ → ℝ} {s : ℝ → ℝ} {partials : ℕ → ℝ → ℝ}
    (hrewrite :
      ∀ n,
        (∫ x in a..b, partials n x) =
          (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x))
    (htend :
      Filter.Tendsto (fun n => ∫ x in a..b, partials n x) Filter.atTop
        (𝓝 (∫ x in a..b, s x))) :
    Filter.Tendsto
      (fun n => (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x))
      Filter.atTop (𝓝 (∫ x in a..b, s x)) := by
  first
  | exact _root_.Filter.Tendsto.congr
  | exact _root_.Filter.Tendsto.congr (a := a) (b := b) (fseq := fseq) (s := s) (partials := partials) (hrewrite := hrewrite) (htend := htend)
  | solve | apply _root_.Filter.Tendsto.congr <;> assumption
  | solve | symm; apply _root_.Filter.Tendsto.congr <;> assumption

#print axioms recovered_8
alias «helperForTheorem_3_8_tendsto_integral_partials» := recovered_8

lemma recovered_9
    {g : ℕ → ℝ} {L : ℝ}
    (h :
      Filter.Tendsto (fun n => (Finset.range n).sum g) Filter.atTop (𝓝 L)) :
    HasSum g L (L := SummationFilter.conditional ℕ) := by
  unfold HasSum
  have h' :
      Filter.Tendsto
        ((fun s : Finset ℕ => ∑ b ∈ s, g b) ∘ Finset.range)
        Filter.atTop (𝓝 L) := by
    simpa [Function.comp] using h
  have h'' :
      Filter.Tendsto (fun s : Finset ℕ => ∑ b ∈ s, g b)
        (Filter.map Finset.range Filter.atTop) (𝓝 L) :=
    (Filter.tendsto_map' h')
  rw [SummationFilter.conditional_filter_eq_map_range]
  exact h''

/-  Helper for Theorem 3.8: conditional summation of integrals from uniform convergence. -/

#print axioms recovered_9
alias «helperForTheorem_3_8_hasSumConditional_of_tendsto_range» := recovered_9

lemma recovered_10
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {s : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif :
      TendstoUniformlyOn
        (fun n x => (Finset.range n).sum (fun i => fseq i x))
        s Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable s (μ := MeasureTheory.volume) a b ∧
      HasSum (fun n => ∫ x in a..b, fseq n x) (∫ x in a..b, s x)
        (L := SummationFilter.conditional ℕ) := by
  set partials : ℕ → ℝ → ℝ := fun n x => (Finset.range n).sum (fun i => fseq i x)
  have hpartials_int :
      ∀ n, IntervalIntegrable (partials n) (μ := MeasureTheory.volume) a b := by
    intro n
    have h :=
      helperForTheorem_3_8_intervalIntegrable_partialSums
        (a := a) (b := b) (fseq := fseq) h_integrable n
    simpa [partials] using h
  have h_unif' :
      TendstoUniformlyOn partials s Filter.atTop (Set.Icc a b) := by
    simpa [partials] using h_unif
  have hmain :=
    uniformLimit_intervalIntegral (a := a) (b := b) hab hpartials_int h_unif'
  rcases hmain with ⟨hs_int, htend⟩
  have htend' :
      Filter.Tendsto
        (fun n => (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x))
        Filter.atTop (𝓝 (∫ x in a..b, s x)) := by
    have hrewrite :
        ∀ n,
          (∫ x in a..b, partials n x) =
            (Finset.range n).sum (fun i => ∫ x in a..b, fseq i x) := by
      intro n
      have h :=
        helperForTheorem_3_8_intervalIntegral_partialSums
          (a := a) (b := b) (fseq := fseq) h_integrable n
      simpa [partials] using h
    exact
      helperForTheorem_3_8_tendsto_integral_partials
        (a := a) (b := b) (fseq := fseq) (s := s) (partials := partials)
        hrewrite htend
  have h_hasSum_conditional :
      HasSum (fun n => ∫ x in a..b, fseq n x) (∫ x in a..b, s x)
        (L := SummationFilter.conditional ℕ) := by
    exact helperForTheorem_3_8_hasSumConditional_of_tendsto_range htend'
  exact And.intro hs_int h_hasSum_conditional
#print axioms recovered_10
alias «helperForTheorem_3_8_intervalIntegral_hasSumConditional» := recovered_10

lemma recovered_11
    {f : ℕ → ℝ} {L : ℝ}
    (h_cond : HasSum f L (L := SummationFilter.conditional ℕ))
    (h_summable : Summable f) :
    HasSum f L := by
  have htsum_cond :
      (∑'[SummationFilter.conditional ℕ] n, f n) = L := h_cond.tsum_eq
  have htsum_eq :
      (∑'[SummationFilter.conditional ℕ] n, f n) = (∑' n, f n) := by
    simpa using
      (tsum_eq_of_summable_unconditional
        (L := SummationFilter.conditional ℕ) (f := f) h_summable)
  have hsum_uncond : (∑' n, f n) = L := by
    calc
      (∑' n, f n) = (∑'[SummationFilter.conditional ℕ] n, f n) := by
        simpa using htsum_eq.symm
      _ = L := htsum_cond
  have h_hasSum_uncond : HasSum f (∑' n, f n) := Summable.hasSum (f := f) h_summable
  simpa [hsum_uncond] using h_hasSum_uncond

/-  Theorem 3.8: Let `a < b` and let `f^{(n)}` be Riemann-integrable on `[a,b]`.
Assume the series `∑ f^{(n)}(x)` converges uniformly on `[a,b]` to `s(x)`. Then `s`
is Riemann-integrable on `[a,b]` and
`∫_{[a,b]} s = ∑_{n=1}^∞ ∫_{[a,b]} f^{(n)}`. -/

#print axioms recovered_11
alias «helperForTheorem_3_8_hasSum_of_summable_unconditional» := recovered_11

theorem recovered_12
    {a b : ℝ} (hab : a < b) {fseq : ℕ → ℝ → ℝ} {s : ℝ → ℝ}
    (h_integrable : ∀ n, IntervalIntegrable (fseq n) (μ := MeasureTheory.volume) a b)
    (h_unif :
      TendstoUniformlyOn
        (fun n x => (Finset.range n).sum (fun i => fseq i x))
        s Filter.atTop (Set.Icc a b)) :
    IntervalIntegrable s (μ := MeasureTheory.volume) a b ∧
      HasSum (fun n => ∫ x in a..b, fseq n x) (∫ x in a..b, s x)
        (L := SummationFilter.conditional ℕ) := by
  first
  | exact _root_.intervalIntegral.integrable_and_hasSum_integral_of_tendstoUniformlyOn
  | exact _root_.intervalIntegral.integrable_and_hasSum_integral_of_tendstoUniformlyOn (a := a) (b := b) (hab := hab) (fseq := fseq) (s := s) (h_integrable := h_integrable) (h_unif := h_unif)
  | solve | apply _root_.intervalIntegral.integrable_and_hasSum_integral_of_tendstoUniformlyOn <;> assumption
  | solve | symm; apply _root_.intervalIntegral.integrable_and_hasSum_integral_of_tendstoUniformlyOn <;> assumption

#print axioms recovered_12
alias «uniformSeries_intervalIntegral» := recovered_12

lemma recovered_13
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ n / n) (-Real.log (1 - r)) := by
  have hr_norm : ‖(r : ℂ)‖ < 1 := by
    simpa [RCLike.norm_ofReal, abs_of_pos hr0] using hr1
  have hcomplex :
      HasSum (fun n : ℕ ↦ (r : ℂ) ^ n / n) (-Complex.log (1 - (r : ℂ))) :=
    Complex.hasSum_taylorSeries_neg_log (z := (r : ℂ)) hr_norm
  have hpos : 0 ≤ 1 - r := (sub_pos.mpr hr1).le
  have hlog : Complex.log (1 - (r : ℂ)) = ((Real.log (1 - r) : ℝ) : ℂ) := by
    simpa using (Complex.ofReal_log (x := (1 - r)) hpos).symm
  have hlog' :
      -Complex.log (1 - (r : ℂ)) = ((-Real.log (1 - r) : ℝ) : ℂ) := by
    calc
      -Complex.log (1 - (r : ℂ)) = -((Real.log (1 - r) : ℝ) : ℂ) := by
        rw [hlog]
      _ = ((-Real.log (1 - r) : ℝ) : ℂ) := by simp
  have hcomplex' :
      HasSum (fun n : ℕ ↦ ((r ^ n / n : ℝ) : ℂ))
        ((-Real.log (1 - r) : ℝ) : ℂ) := by
    simpa [hlog'] using hcomplex
  exact (Complex.hasSum_ofReal).1 hcomplex'

/-  Helper for Example 3.6.3 : shift the index in `∑ r^n / n`. -/

#print axioms recovered_13
alias «helperForExample_3_6_3_hasSum_power_div» := recovered_13

lemma recovered_14
    {r : ℝ} (h : Summable (fun n : ℕ ↦ r ^ n / n)) :
    (∑' n : ℕ, r ^ (n + 1) / (n + 1)) = ∑' n : ℕ, r ^ n / n := by
  have hsum := (Summable.sum_add_tsum_nat_add 1 h)
  simpa [Finset.sum_range_one] using hsum

/-  Example 3.6.3 : For every real number `r` with `0 < r < 1`, the identity
`-log(1-r) = ∑_{n=0}^∞ r^{n+1}/(n+1)` holds. -/

#print axioms recovered_14
alias «helperForExample_3_6_3_tsum_shift_pow_div» := recovered_14

theorem recovered_15
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    -Real.log (1 - r) = ∑' n : ℕ, r ^ (n + 1) / (n + 1) := by
  first
  | exact _root_.log_one_sub_eq_tsum_power_div
  | exact _root_.log_one_sub_eq_tsum_power_div (r := r) (hr0 := hr0) (hr1 := hr1)
  | solve | apply _root_.log_one_sub_eq_tsum_power_div <;> assumption
  | solve | symm; apply _root_.log_one_sub_eq_tsum_power_div <;> assumption

#print axioms recovered_15
alias «log_one_sub_eq_tsum_power_div» := recovered_15
end Section06
end Chap03



end Recovery_F_2f45253df3bef1ea5762c9f0
