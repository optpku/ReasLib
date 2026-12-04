module

public import ReasLib.Analysis.Convex.Perspective.FiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import ReasLib.Analysis.Convex.PhiDivergence
public import ReasLib.Analysis.Convex.Conjugate.NegativeEntropy
public import ReasLib.Topology.Semicontinuity.Envelope
import ReasLib.Topology.Semicontinuity.EReal
import ReasLib.Topology.Semicontinuity.EnvelopeEpigraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace ERealFunction

/-- The scalar entropy generator is `t ↦ t log t` on the positive half-line and `+∞`
elsewhere. -/
noncomputable def relativeEntropyGenerator : ℝ → EReal :=
  fun t ↦ if 0 < t then ((t * Real.log t : ℝ) : EReal) else ⊤

/-- A real-height epigraph point of the scalar entropy generator has positive argument and
height at least `t log t`. -/
private lemma mem_realEpigraph_relativeEntropyGenerator_iff {t r : ℝ} :
    (t, r) ∈ realEpigraph relativeEntropyGenerator ↔ 0 < t ∧ t * Real.log t ≤ r := by
  by_cases ht : 0 < t
  · rw [mem_realEpigraph, relativeEntropyGenerator, if_pos ht, EReal.coe_le_coe_iff]
    exact (and_iff_right ht).symm
  · simp [relativeEntropyGenerator, ht]

/-- The scalar entropy generator never takes the value `-∞`. -/
private lemma relativeEntropyGenerator_ne_bot (t : ℝ) :
    relativeEntropyGenerator t ≠ ⊥ := by
  by_cases ht : 0 < t
  · rw [relativeEntropyGenerator, if_pos ht]
    exact EReal.coe_ne_bot (t * Real.log t)
  · simp [relativeEntropyGenerator, ht]

/-- The scalar entropy generator has convex real-height epigraph. -/
theorem convex_realEpigraph_relativeEntropyGenerator :
    Convex ℝ (realEpigraph relativeEntropyGenerator) := by
  refine (convex_iff_forall_pos).2 ?_
  intro p hp q hq a b ha hb hab
  rcases p with ⟨x, ξ⟩
  rcases q with ⟨y, η⟩
  rw [mem_realEpigraph_relativeEntropyGenerator_iff] at hp hq
  change (a * x + b * y, a * ξ + b * η) ∈ realEpigraph relativeEntropyGenerator
  rw [mem_realEpigraph_relativeEntropyGenerator_iff]
  refine ⟨add_pos (mul_pos ha hp.1) (mul_pos hb hq.1), ?_⟩
  -- The derivative log t + 1 increases on the positive half-line. The real convexity theorem
  -- on the nonnegative half-line supplies the Jensen inequality at these positive endpoints.
  have hmulLog :
      (a * x + b * y) * Real.log (a * x + b * y) ≤
        a * (x * Real.log x) + b * (y * Real.log y) :=
    Real.convexOn_mul_log.2
      (show x ∈ Set.Ici (0 : ℝ) from hp.1.le)
      (show y ∈ Set.Ici (0 : ℝ) from hq.1.le)
      ha.le hb.le hab
  exact hmulLog.trans (add_le_add (mul_le_mul_of_nonneg_left hp.2 ha.le)
    (mul_le_mul_of_nonneg_left hq.2 hb.le))

/-- Relative entropy on pairs of real vectors indexed by `Fin N`, given by the coordinate
perspective sum of the scalar entropy generator. -/
noncomputable def relativeEntropy (N : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) → EReal :=
  coordinatePerspectiveSum (Fin N) relativeEntropyGenerator

/-- Relative entropy on any pair of vectors is the coordinate perspective sum of the
strict-positive scalar entropy generator. -/
@[simp] theorem relativeEntropy_apply (N : ℕ) (x y : Fin N → ℝ) :
    relativeEntropy N (x, y) =
      coordinatePerspectiveSum (Fin N) relativeEntropyGenerator (x, y) := rfl

/-- When every coordinate of both vectors is strictly positive, relative entropy is the sum
`∑ i, x i * log (x i / y i)`. -/
theorem relativeEntropy_apply_of_pos (N : ℕ) (x y : Fin N → ℝ)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    relativeEntropy N (x, y) =
      ∑ i, ((x i * Real.log (x i / y i) : ℝ) : EReal) := by
  rw [relativeEntropy, coordinatePerspectiveSum_apply_of_pos (Fin N) relativeEntropyGenerator x y hy]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hdiv_pos : 0 < x i / y i := div_pos (hx i) (hy i)
  rw [relativeEntropyGenerator, if_pos hdiv_pos, ← EReal.coe_mul, ← mul_assoc,
    mul_div_cancel₀ _ (hy i).ne']

/-- Relative entropy is `+∞` if either vector has a nonpositive coordinate. -/
theorem relativeEntropy_apply_of_not_pos (N : ℕ) (x y : Fin N → ℝ)
    (h : ¬ ((∀ i, 0 < x i) ∧ (∀ i, 0 < y i))) : relativeEntropy N (x, y) = ⊤ := by
  by_cases hy : ∀ i, 0 < y i
  · obtain ⟨i, hxi⟩ := not_forall.mp (fun hx ↦ h ⟨hx, hy⟩)
    rw [relativeEntropy,
      coordinatePerspectiveSum_apply_of_pos (Fin N) relativeEntropyGenerator x y hy]
    let term (j : Fin N) (z : Fin N → ℝ) : EReal :=
      (y j : EReal) * relativeEntropyGenerator (z j / y j)
    have hterm_ne_bot (j : Fin N) (z : Fin N → ℝ) : term j z ≠ ⊥ := by
      dsimp only [term]
      rw [EReal.mul_ne_bot]
      exact ⟨Or.inl (EReal.coe_ne_bot (y j)), Or.inr (relativeEntropyGenerator_ne_bot _),
        Or.inl (EReal.coe_ne_top (y j)), Or.inl (EReal.coe_nonneg.mpr (hy j).le)⟩
    have hterm_top : term i x = ⊤ := by
      have hdiv : ¬ 0 < x i / y i := not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
        (le_of_not_gt hxi) (hy i).le)
      dsimp only [term]
      rw [relativeEntropyGenerator, if_neg hdiv, EReal.coe_mul_top_of_pos (hy i)]
    change (∑ j, term j x) = ⊤
    by_contra hsum_ne_top
    have hsum : x ∈ effective_domain (fun z ↦ ∑ j, term j z) :=
      mem_effective_domain_iff_ne_top.mpr hsum_ne_top
    have hi := (mem_effectiveDomain_finset_sumOn_iff_forall term Finset.univ
      (fun j _ z ↦ hterm_ne_bot j z) x).mp hsum i (Finset.mem_univ i)
    exact (mem_effective_domain_iff_ne_top.mp hi) hterm_top
  · rw [relativeEntropy, coordinatePerspectiveSum, if_neg hy]

/-- On pairs of real vectors indexed by `Fin N`, relative entropy has a jointly convex real-height
epigraph. It is the logarithmic sum on the strictly positive orthant and `+∞` elsewhere. -/
theorem convex_realEpigraph_relativeEntropy (N : ℕ) :
    Convex ℝ (realEpigraph (relativeEntropy N)) :=
  convex_coordinatePerspectiveSum (Fin N) relativeEntropyGenerator
    relativeEntropyGenerator_ne_bot convex_realEpigraph_relativeEntropyGenerator

open Set

/-- The coordinates that obstruct finiteness in the lower semicontinuous extension of the
finite-dimensional relative entropy. -/
noncomputable def relativeEntropyExceptionalIndices {N : ℕ} (x y : Fin N → ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i ↦ (x i ≠ 0 ∧ y i = 0) ∨ (x i < 0 ∧ 0 < y i)

/-- The explicit lower semicontinuous hull of finite-dimensional relative entropy. If every
coordinate of `y` is nonnegative, `x` vanishes wherever `y` vanishes, and `x` is nonnegative
wherever `y` is positive, the value is the sum of `x i * log (x i / y i)` over the common
positive coordinates. Otherwise the value is `+∞`. -/
noncomputable def relativeEntropyHull (N : ℕ) :
    ((Fin N → ℝ) × (Fin N → ℝ)) → EReal :=
  fun p ↦
    let x := p.1
    let y := p.2
    if negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y = ∅ then
      ∑ i ∈ positiveScaleIndices x ∩ positiveScaleIndices y,
        (((x i) * Real.log (x i / y i) : ℝ) : EReal)
    else
      ⊤

/-- The relative entropy hull is the logarithmic sum over common positive coordinates when
there are no negative scales or exceptional indices, and `+∞` otherwise. -/
@[simp] theorem relativeEntropyHull_apply (N : ℕ) (x y : Fin N → ℝ) :
    relativeEntropyHull N (x, y) =
      if negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y = ∅ then
        ∑ i ∈ positiveScaleIndices x ∩ positiveScaleIndices y,
          (((x i) * Real.log (x i / y i) : ℝ) : EReal)
      else
        ⊤ := rfl

/-- The scalar negative entropy never takes the value `-∞`. -/
private theorem closed_relative_entropy_generator_ereal_ne_bot (t : ℝ) :
    negative_entropy_scalar t ≠ ⊥ := by
  by_cases ht : 0 ≤ t
  · rw [negative_entropy_scalar_of_nonneg ht]
    exact EReal.coe_ne_bot _
  · rw [negative_entropy_scalar_of_neg (lt_of_not_ge ht)]
    exact top_ne_bot

/-- The closed scalar entropy generator, valued above `-∞), is `t log t` for `t > 0`,
zero at the origin, and `+∞` for `t < 0`. -/
noncomputable def closed_relative_entropy_generator : ℝ → Set.Ioi (⊥ : EReal) :=
  fun t ↦
    ⟨negative_entropy_scalar t,
      by
        as_aux_lemma =>
          exact lt_of_le_of_ne bot_le (closed_relative_entropy_generator_ereal_ne_bot t).symm⟩

/-- Coercing the closed scalar entropy generator to `EReal` gives the scalar negative entropy. -/
@[simp] theorem closed_relative_entropy_generator_coe (t : ℝ) :
    (closed_relative_entropy_generator t : EReal) = negative_entropy_scalar t := rfl

/-- On the positive half-line the closed scalar entropy generator agrees with `t ↦ t log t`. -/
@[simp] theorem closed_relative_entropy_generator_apply_of_pos {t : ℝ} (ht : 0 < t) :
    (closed_relative_entropy_generator t : EReal) = ((t * Real.log t : ℝ) : EReal) :=
  (closed_relative_entropy_generator_coe t).trans (negative_entropy_scalar_of_nonneg ht.le)

/-- The closed scalar entropy generator is zero at the origin. -/
@[simp] theorem closed_relative_entropy_generator_apply_zero :
    (closed_relative_entropy_generator 0 : EReal) = 0 := by
  rw [closed_relative_entropy_generator_coe, negative_entropy_scalar_of_nonneg le_rfl, zero_mul,
    EReal.coe_zero]

/-- The closed scalar entropy generator takes the value `+∞` on the negative half-line. -/
@[simp] theorem closed_relative_entropy_generator_apply_of_neg {t : ℝ} (ht : t < 0) :
    (closed_relative_entropy_generator t : EReal) = ⊤ :=
  (closed_relative_entropy_generator_coe t).trans (negative_entropy_scalar_of_neg ht)

/-- On the nonnegative half-line the closed scalar entropy generator is the real function
`t ↦ t log t`. -/
@[simp] theorem closed_relative_entropy_generator_apply_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    (closed_relative_entropy_generator t : EReal) = ((t * Real.log t : ℝ) : EReal) :=
  (closed_relative_entropy_generator_coe t).trans (negative_entropy_scalar_of_nonneg ht)

/-- Real-height epigraph membership for the closed scalar entropy
generator is exactly nonnegativity together with the logarithmic height bound. -/
private lemma mem_epigraph_closed_relative_entropy_generator_iff {t r : ℝ} :
    (t, r) ∈ _root_.realEpigraph (fun s : ℝ ↦ (closed_relative_entropy_generator s : EReal)) ↔
      0 ≤ t ∧ t * Real.log t ≤ r := by
  rw [_root_.mem_realEpigraph]
  change (closed_relative_entropy_generator t : EReal) ≤ (r : EReal) ↔
    0 ≤ t ∧ t * Real.log t ≤ r
  by_cases ht : 0 ≤ t
  · rw [closed_relative_entropy_generator_apply_of_nonneg ht,
      EReal.coe_le_coe_iff, and_iff_right ht]
  · rw [closed_relative_entropy_generator_apply_of_neg (lt_of_not_ge ht)]
    simp [ht]

/-- The effective domain of the closed scalar entropy generator is the
nonnegative half-line. -/
@[simp] private theorem effectiveDomain_closed_relative_entropy_generator :
    effectiveDomain closed_relative_entropy_generator = Set.Ici (0 : ℝ) := by
  ext t
  constructor
  · intro ht
    rw [mem_effectiveDomain_iff] at ht
    by_contra hneg
    have ht_neg : t < 0 := lt_of_not_ge hneg
    have hval : (closed_relative_entropy_generator t : EReal) = ⊤ :=
      closed_relative_entropy_generator_apply_of_neg ht_neg
    have hlt : (⊤ : EReal) < ⊤ := by
      rw [hval] at ht
      exact ht
    exact (lt_irrefl (⊤ : EReal)) hlt
  · intro ht
    rw [mem_effectiveDomain_iff]
    rw [closed_relative_entropy_generator_apply_of_nonneg ht]
    exact EReal.coe_lt_top _

/-- The quotient by the norm eventually dominates `log ‖t‖`. -/
private theorem closed_relative_entropy_generator_div_norm_eventually_ge_log_norm :
    ∀ᶠ t in Filter.comap (fun t : ℝ ↦ ‖t‖) Filter.atTop,
      ((Real.log ‖t‖ : ℝ) : EReal) ≤
        (closed_relative_entropy_generator t : EReal) / ‖t‖ := by
  have htail :
      ∀ᶠ t in Filter.comap (fun t : ℝ ↦ ‖t‖) Filter.atTop, 1 ≤ ‖t‖ := by
    exact
      (Filter.tendsto_comap :
        Filter.Tendsto (fun t : ℝ ↦ ‖t‖)
          (Filter.comap (fun t : ℝ ↦ ‖t‖) Filter.atTop) Filter.atTop).eventually_ge_atTop 1
  filter_upwards [htail] with t ht
  by_cases ht_neg : t < 0
  · -- On the negative half-line the numerator is already `⊤`.
    have hnorm_pos : 0 < ((‖t‖ : ℝ) : EReal) := by
      exact_mod_cast norm_pos_iff.mpr (ne_of_lt ht_neg)
    rw [closed_relative_entropy_generator_apply_of_neg ht_neg,
      EReal.top_div_of_pos_ne_top hnorm_pos (EReal.coe_ne_top _)]
    exact le_top
  · have ht_nonneg : 0 ≤ t := le_of_not_gt ht_neg
    have hnorm_eq : ‖t‖ = t := abs_of_nonneg ht_nonneg
    have ht_one : 1 ≤ t := by simpa [hnorm_eq] using ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
    rw [hnorm_eq, closed_relative_entropy_generator_apply_of_pos ht_pos, ← EReal.coe_div]
    have hquot : (t * Real.log t) / t = Real.log t := by
      field_simp [ht_pos.ne']
    simpa [hnorm_eq, hquot]

/-- The explicit branch formula is a pointwise minorant of the original
Kullback-Leibler divergence. -/
private theorem relativeEntropyHull_le_relativeEntropy (N : ℕ) :
    relativeEntropyHull N ≤ relativeEntropy N := by
  rintro ⟨x, y⟩
  by_cases hpos : (∀ i, 0 < x i) ∧ (∀ i, 0 < y i)
  · obtain ⟨hx, hy⟩ := hpos
    have hbranch :
        negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y = ∅ := by
      -- In the strictly positive regime, neither the negative-index set nor the exceptional set
      -- contributes any coordinates.
      ext i
      simp [negativeScaleIndices, relativeEntropyExceptionalIndices, hy i, (hx i).ne', (hy i).ne',
        not_lt.mpr (hy i).le, not_lt.mpr (le_of_lt (hx i))]
    have hpositive_univ : positiveScaleIndices x ∩ positiveScaleIndices y = Finset.univ := by
      -- Every coordinate belongs to both positive-index sets in this branch.
      ext i
      simp [positiveScaleIndices, hx i, hy i]
    simp only [relativeEntropyHull_apply, if_pos hbranch,
      relativeEntropy_apply_of_pos N x y hx hy, hpositive_univ, le_refl]
  · rw [relativeEntropy_apply_of_not_pos N x y hpos]
    exact le_top

/-- The closed scalar entropy generator belongs to `Γ₀(ℝ)`. -/
theorem closed_relative_entropy_generator_mem_gammaZero :
    closed_relative_entropy_generator ∈ Γ₀(ℝ) := by
  -- The real-height epigraph is cut out by two closed inequalities, so lower semicontinuity comes
  -- from the closed-epigraph criterion. Convexity then reduces to the usual Jensen inequality for
  -- `t ↦ t log t` on `[0, ∞)`.
  refine ⟨?_, ?_⟩
  · have hepigraph :
        _root_.realEpigraph (fun s : ℝ ↦ (closed_relative_entropy_generator s : EReal)) =
          {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 * Real.log p.1 ≤ p.2} := by
        ext p
        rcases p with ⟨t, r⟩
        exact mem_epigraph_closed_relative_entropy_generator_iff
    have hnonneg_closed : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} :=
      isClosed_le continuous_const continuous_fst
    have hineq_closed : IsClosed {p : ℝ × ℝ | p.1 * Real.log p.1 ≤ p.2} :=
      isClosed_le (Real.continuous_mul_log.comp continuous_fst) continuous_snd
    have hclosed_epi :
        IsClosed (_root_.realEpigraph (fun s : ℝ ↦ (closed_relative_entropy_generator s : EReal))) := by
      rw [hepigraph]
      exact hnonneg_closed.inter hineq_closed
    exact
      (_root_.lowerSemicontinuous_iff_isClosed_real_epigraph
        (fun s : ℝ ↦ (closed_relative_entropy_generator s : EReal))).2
          hclosed_epi
  · refine ⟨?_, subset_rfl, ?_⟩
    · rw [effectiveDomain_closed_relative_entropy_generator]
      exact ⟨0, by simp⟩
    intro x hx y hy α hα0 hα1
    rw [effectiveDomain_closed_relative_entropy_generator] at hx hy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hβ0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
    have hcombo0 : 0 ≤ α * x + (1 - α) * y :=
      add_nonneg (mul_nonneg hα0.le hx0) (mul_nonneg hβ0 hy0)
    have hconv :
        (α * x + (1 - α) * y) * Real.log (α * x + (1 - α) * y) ≤
          α * (x * Real.log x) + (1 - α) * (y * Real.log y) :=
      Real.convexOn_mul_log.2 hx0 hy0 hα0.le hβ0 (by ring)
    have hmain :
        (closed_relative_entropy_generator (α * x + (1 - α) * y) : EReal) ≤
          (α : EReal) * (closed_relative_entropy_generator x : EReal) +
            (1 - α : EReal) * (closed_relative_entropy_generator y : EReal) := by
      rw [closed_relative_entropy_generator_apply_of_nonneg hcombo0,
        closed_relative_entropy_generator_apply_of_nonneg hx0,
        closed_relative_entropy_generator_apply_of_nonneg hy0]
      have hleft :
          (((α * x + (1 - α) * y) * Real.log (α * x + (1 - α) * y) : ℝ) : EReal) ≤
            ((α * (x * Real.log x) + (1 - α) * (y * Real.log y) : ℝ) : EReal) := by
        exact_mod_cast hconv
      have hright :
          ((α * (x * Real.log x) + (1 - α) * (y * Real.log y) : ℝ) : EReal) =
            (α : EReal) * (((x * Real.log x : ℝ) : EReal)) +
              (1 - α : EReal) * (((y * Real.log y : ℝ) : EReal)) := by
        have hcoef :
            (((1 - α : ℝ) : EReal)) = (1 - α : EReal) := by
          norm_num
        calc
          ((α * (x * Real.log x) + (1 - α) * (y * Real.log y) : ℝ) : EReal)
              = (((α * (x * Real.log x) : ℝ) : EReal) +
                  (((1 - α) * (y * Real.log y) : ℝ) : EReal)) := by
                  rw [EReal.coe_add]
          _ = (α : EReal) * (((x * Real.log x : ℝ) : EReal)) +
                (((1 - α) * (y * Real.log y) : ℝ) : EReal) := by
                  rfl
          _ = (α : EReal) * (((x * Real.log x : ℝ) : EReal)) +
                (((1 - α : ℝ) : EReal) * (((y * Real.log y : ℝ) : EReal))) := by
                  rfl
          _ = (α : EReal) * (((x * Real.log x : ℝ) : EReal)) +
                (1 - α : EReal) * (((y * Real.log y : ℝ) : EReal)) := by
                  rw [hcoef]
      simpa [hright] using hleft
    change (closed_relative_entropy_generator (α * x + (1 - α) * y) : EReal) ≤
      (α : EReal) * (closed_relative_entropy_generator x : EReal) +
        (1 - α : EReal) * (closed_relative_entropy_generator y : EReal)
    exact hmain

/-- The closed scalar entropy generator is supercoercive. -/
theorem closed_relative_entropy_generator_supercoercive :
    Filter.Tendsto (fun t : ℝ ↦ (closed_relative_entropy_generator t : EReal) / ‖t‖)
      (Filter.comap (fun t : ℝ ↦ ‖t‖) Filter.atTop) (nhds (⊤ : EReal)) := by
  -- On the tail `1 ≤ ‖t‖`, the quotient dominates `log ‖t‖`, which tends to `+∞`.
  have hlog_top :
      Filter.Tendsto (fun t : ℝ ↦ ((Real.log ‖t‖ : ℝ) : EReal))
        (Filter.comap (fun t : ℝ ↦ ‖t‖) Filter.atTop) (nhds (⊤ : EReal)) := by
    rw [EReal.tendsto_nhds_top_iff_real]
    intro x
    have hlog_real :
        ∀ᶠ a : ℝ in Filter.comap (fun t : ℝ ↦ ‖t‖) Filter.atTop, x < Real.log ‖a‖ :=
      (Real.tendsto_log_atTop.comp <|
          (Filter.tendsto_comap :
            Filter.Tendsto (fun t : ℝ ↦ ‖t‖)
              (Filter.comap (fun t : ℝ ↦ ‖t‖) Filter.atTop) Filter.atTop)).eventually_gt_atTop x
    exact hlog_real.mono fun a ha ↦ by exact_mod_cast ha
  rw [EReal.tendsto_nhds_top_iff_real] at hlog_top ⊢
  intro x
  exact (hlog_top x).and closed_relative_entropy_generator_div_norm_eventually_ge_log_norm |>.mono
    (fun t ht ↦ lt_of_lt_of_le ht.1 ht.2)

/-- A positive finite weight times a closed entropy scalar summand still
avoids `-∞`. -/
private theorem scaled_closed_relative_entropy_generator_ne_bot {y t : ℝ} (hy : 0 < y) :
    (y : EReal) * (closed_relative_entropy_generator t : EReal) ≠ ⊥ := by
  by_cases ht : 0 < t
  · -- On the positive branch the weighted value is a finite real cast.
    rw [closed_relative_entropy_generator_apply_of_pos ht, EReal.coe_mul]
    exact EReal.coe_ne_bot _
  · by_cases hzero : t = 0
    · -- At the origin the scalar value is `0`, so the product is `0`.
      rw [hzero, closed_relative_entropy_generator_apply_zero]
      simp
    · have htneg : t < 0 := lt_of_le_of_ne (le_of_not_gt ht) hzero
      -- On the negative branch the scalar value is `+∞`, and the positive weight preserves `+∞`.
      rw [closed_relative_entropy_generator_apply_of_neg htneg, EReal.coe_mul_top_of_pos hy]
      simp

/-- The explicit branch formula is exactly the finite-dimensional
`coordinatePhiDivergence` attached to the closed scalar entropy generator. -/
theorem coordinatePhiDivergence_entropy_eq_hull
    (N : ℕ) (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    (coordinatePhiDivergence N closed_relative_entropy_generator
      closed_relative_entropy_generator_mem_gammaZero.2.nonempty p : EReal) =
      relativeEntropyHull N p := by
  classical
  rcases p with ⟨x, y⟩
  -- Supercoercivity reduces the closed perspective formula to a sum over positive scales.
  rw [coordinatePhiDivergence_eq_of_supercoercive N
    closed_relative_entropy_generator closed_relative_entropy_generator_mem_gammaZero
    closed_relative_entropy_generator_supercoercive x y]
  by_cases hbranch :
      negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y = ∅
  · -- When the exceptional union is empty, the reduced formula is finite and only the common
    -- positive coordinates contribute.
    have hneg_empty : negativeScaleIndices y = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro i hi
      have : i ∈ negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y :=
        Finset.mem_union.mpr (Or.inl hi)
      rw [hbranch] at this
      simpa using this
    have hzero_branch :
        ∀ i ∈ zeroScaleIndices y, x i = 0 := by
      intro i hi
      by_cases hxi : x i = 0
      · exact hxi
      · have hy0 : y i = 0 := by
          simpa [zeroScaleIndices] using hi
        have hi' : i ∈ relativeEntropyExceptionalIndices x y := by
          simp [relativeEntropyExceptionalIndices, hy0, hxi]
        have : i ∈ negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y :=
          Finset.mem_union.mpr (Or.inr hi')
        rw [hbranch] at this
        simpa using this
    rw [if_pos ⟨hneg_empty, hzero_branch⟩, relativeEntropyHull_apply,
      if_pos hbranch]
    have hsum_terms :
        ∀ i ∈ positiveScaleIndices y,
          (y i : EReal) * (closed_relative_entropy_generator (x i / y i) : EReal) =
            if 0 < x i then (((x i) * Real.log (x i / y i) : ℝ) : EReal) else 0 := by
      intro i hi
      have hyi : 0 < y i := by
        simpa [positiveScaleIndices] using hi
      by_cases hxi : 0 < x i
      · have hdiv_pos : 0 < x i / y i := div_pos hxi hyi
        rw [closed_relative_entropy_generator_apply_of_pos hdiv_pos, EReal.coe_mul]
        have hcoord :
            y i * ((x i / y i) * Real.log (x i / y i)) =
              x i * Real.log (x i / y i) := by
          field_simp [(hyi.ne')]
        simp [hxi, congrArg (fun r : ℝ ↦ ((r : ℝ) : EReal)) hcoord.symm]
      · have hx_nonneg : 0 ≤ x i := by
          by_contra hx_neg
          have hxi_neg : x i < 0 := lt_of_not_ge hx_neg
          have hi' : i ∈ relativeEntropyExceptionalIndices x y := by
            simp [relativeEntropyExceptionalIndices, hxi_neg, hyi, hxi_neg.ne']
          have : i ∈ negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y :=
            Finset.mem_union.mpr (Or.inr hi')
          rw [hbranch] at this
          simpa using this
        have hx_zero : x i = 0 := le_antisymm (le_of_not_gt hxi) hx_nonneg
        rw [hx_zero, zero_div, closed_relative_entropy_generator_apply_zero]
        simp [hxi]
    calc
      ∑ i ∈ positiveScaleIndices y,
          (y i : EReal) * (closed_relative_entropy_generator (x i / y i) : EReal)
          = ∑ i ∈ positiveScaleIndices y,
              if 0 < x i then (((x i) * Real.log (x i / y i) : ℝ) : EReal) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact hsum_terms i hi
      _ = ∑ i ∈ (positiveScaleIndices y).filter (fun i ↦ 0 < x i),
            (((x i) * Real.log (x i / y i) : ℝ) : EReal) := by
            rw [Finset.sum_filter]
      _ = ∑ i ∈ positiveScaleIndices x ∩ positiveScaleIndices y,
            (((x i) * Real.log (x i / y i) : ℝ) : EReal) := by
            congr 1
            ext i
            simp [positiveScaleIndices, and_comm,
              and_left_comm, and_assoc]
  · by_cases hreduced :
      negativeScaleIndices y = ∅ ∧
        ∀ i ∈ zeroScaleIndices y, x i = 0
    · -- If the reduced branch is still active, the only possible obstruction is a positive
      -- coordinate with `x i < 0`, which forces one summand to be `+∞`.
      rw [if_pos hreduced, relativeEntropyHull_apply, if_neg hbranch]
      have hex :
          ∃ i, x i < 0 ∧ 0 < y i := by
        have hunion_nonempty :
            (negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr hbranch
        rcases hunion_nonempty.exists_mem with ⟨i, hi⟩
        rcases Finset.mem_union.mp hi with hi_neg | hi_exc
        · simpa [hreduced.1] using hi_neg
        · have hi_cases :
              (x i ≠ 0 ∧ y i = 0) ∨ (x i < 0 ∧ 0 < y i) := by
            simpa [relativeEntropyExceptionalIndices] using hi_exc
          rcases hi_cases with hzero | hposneg
          · have hi_zero : i ∈ zeroScaleIndices y := by
              simpa [zeroScaleIndices, hzero.2]
            -- The zero-coordinate obstruction is excluded by the reduced branch hypothesis.
            exact False.elim (hzero.1 (hreduced.2 i hi_zero))
          · exact ⟨i, hposneg.1, hposneg.2⟩
      rcases hex with ⟨i, hxi_neg, hyi⟩
      have hi_pos : i ∈ positiveScaleIndices y := by
        simpa [positiveScaleIndices] using hyi
      have hterm_top :
          (y i : EReal) * (closed_relative_entropy_generator (x i / y i) : EReal) = ⊤ := by
        have hdiv_neg : x i / y i < 0 := by
          exact div_neg_of_neg_of_pos hxi_neg hyi
        rw [closed_relative_entropy_generator_apply_of_neg hdiv_neg, EReal.coe_mul_top_of_pos hyi]
      refine sum_eq_top_of_term_top (positiveScaleIndices y)
        (fun j ↦ (y j : EReal) * (closed_relative_entropy_generator (x j / y j) : EReal))
        hi_pos hterm_top ?_
      intro j hj
      have hyj : 0 < y j := by simpa [positiveScaleIndices] using hj
      exact scaled_closed_relative_entropy_generator_ne_bot hyj
    · -- Failure of the reduced branch conditions forces both formulas to be `+∞`.
      simpa [relativeEntropyHull_apply, hbranch, hreduced]

/-- The explicit lower semicontinuous hull never takes the value
`-∞`. -/
private theorem relativeEntropyHull_ne_bot (N : ℕ)
    (p : (Fin N → ℝ) × (Fin N → ℝ)) :
    relativeEntropyHull N p ≠ ⊥ := by
  rcases p with ⟨x, y⟩
  rw [relativeEntropyHull_apply]
  by_cases hbranch : negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y = ∅
  · rw [if_pos hbranch]
    exact
      EReal.finset_sum_ne_bot (positiveScaleIndices x ∩ positiveScaleIndices y)
        (fun i ↦ ((x i * Real.log (x i / y i) : ℝ) : EReal))
        (fun _ _ ↦ EReal.coe_ne_bot _)
  · simp [hbranch]

/-- A real upper bound on the hull forces the exceptional union to be empty, the scales to be
nonnegative, and the numerator coordinates to vanish at zero scales and be nonnegative at positive
scales. -/
private theorem relativeEntropyHull_finite_branch_conditions
    {N : ℕ} {x y : Fin N → ℝ} {ξ : ℝ}
    (hξ : relativeEntropyHull N (x, y) ≤ (ξ : EReal)) :
    negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y = ∅ ∧
      (∀ i, 0 ≤ y i) ∧
      (∀ i, y i = 0 → x i = 0) ∧
      (∀ i, 0 < y i → 0 ≤ x i) := by
  have hbranch : negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y = ∅ := by
    rw [relativeEntropyHull_apply] at hξ
    by_cases hcase : negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y = ∅
    · exact hcase
    · simp [hcase] at hξ
  refine ⟨hbranch, ?_, ?_, ?_⟩
  · intro i
    by_contra hy_neg
    have hy_neg' : y i < 0 := lt_of_not_ge hy_neg
    have hi : i ∈ negativeScaleIndices y := by
      simp [negativeScaleIndices, hy_neg']
    have : i ∈ negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y :=
      Finset.mem_union.mpr (Or.inl hi)
    rw [hbranch] at this
    simpa using this
  · intro i hy0
    by_contra hx0
    have hi : i ∈ relativeEntropyExceptionalIndices x y := by
      simp [relativeEntropyExceptionalIndices, hy0, hx0]
    have : i ∈ negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y :=
      Finset.mem_union.mpr (Or.inr hi)
    rw [hbranch] at this
    simpa using this
  · intro i hy_pos
    by_contra hx_nonneg
    have hx_neg : x i < 0 := lt_of_not_ge hx_nonneg
    have hi : i ∈ relativeEntropyExceptionalIndices x y := by
      simp [relativeEntropyExceptionalIndices, hx_neg, hy_pos, hx_neg.ne']
    have : i ∈ negativeScaleIndices y ∪ relativeEntropyExceptionalIndices x y :=
      Finset.mem_union.mpr (Or.inr hi)
    rw [hbranch] at this
    simpa using this

/-- When the denominator stays positive, the regularized scalar entropy
term converges to the finite branch value. -/
private theorem regularized_coordinate_term_tendsto_of_pos_denominator
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    Filter.Tendsto (fun eps : ℝ ↦ (a + eps ^ 2) * Real.log ((a + eps ^ 2) / (b + eps)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * Real.log (a / b))) := by
  let u : ℝ → ℝ := fun eps ↦ (a + eps ^ 2) / (b + eps)
  let v : ℝ → ℝ := fun eps ↦ b + eps
  -- The quotient `u` tends to `a / b`, while `v` tends to `b`; continuity of `x ↦ x log x`
  -- packages the positive-denominator branch into a product limit.
  have hu_cont : ContinuousAt u 0 := by
    dsimp [u]
    exact
      ((continuous_const.add (continuous_id.pow 2)).continuousAt.div
        (continuous_const.add continuous_id).continuousAt (by simpa using hb.ne'))
  have hv_tendsto : Filter.Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (nhds b) := by
    simpa [v, Pi.add_def, id_def] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        ((continuous_const.add continuous_id).tendsto 0))
  have hu_mul_log_tendsto :
      Filter.Tendsto (fun eps : ℝ ↦ u eps * Real.log (u eps))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((a / b) * Real.log (a / b))) := by
    simpa [Function.comp_def, u] using
      (tendsto_nhdsWithin_of_tendsto_nhds
        ((Real.continuous_mul_log.continuousAt.comp hu_cont).tendsto))
  have hprod :
      Filter.Tendsto (fun eps : ℝ ↦ v eps * (u eps * Real.log (u eps)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (b * ((a / b) * Real.log (a / b)))) := by
    exact hv_tendsto.mul hu_mul_log_tendsto
  have hrew :
      (fun eps : ℝ ↦ (a + eps ^ 2) * Real.log ((a + eps ^ 2) / (b + eps))) =ᶠ[
        nhdsWithin 0 (Set.Ioi 0)] fun eps ↦ v eps * (u eps * Real.log (u eps)) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have heps_pos : 0 < eps := heps
    have hden : b + eps ≠ 0 := by
      linarith
    dsimp [u, v]
    field_simp [hden]
  have hmain :
      Filter.Tendsto (fun eps : ℝ ↦ (a + eps ^ 2) * Real.log ((a + eps ^ 2) / (b + eps)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (b * ((a / b) * Real.log (a / b)))) :=
    Filter.Tendsto.congr' hrew.symm hprod
  have htarget : b * ((a / b) * Real.log (a / b)) = a * Real.log (a / b) := by
    field_simp [hb.ne']
  simpa [htarget] using hmain

/-- The zero-coordinate regularization contributes vanishing entropy. -/
private theorem regularized_zero_coordinate_tendsto :
    Filter.Tendsto (fun eps : ℝ ↦ (eps ^ 2) * Real.log eps)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  -- Rewrite as `eps * (eps log eps)` so that continuity of `x ↦ x log x` at the origin closes
  -- the limit.
  have hcont :
      Continuous (fun eps : ℝ ↦ eps * (eps * Real.log eps)) := by
    simpa [Pi.mul_def, id_def, mul_assoc] using continuous_id.mul Real.continuous_mul_log
  have hmain :
      Filter.Tendsto (fun eps : ℝ ↦ eps * (eps * Real.log eps))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * (0 * Real.log 0))) := by
    exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)
  have hrew :
      (fun eps : ℝ ↦ (eps ^ 2) * Real.log eps) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun eps ↦ eps * (eps * Real.log eps) := by
    exact Filter.Eventually.of_forall fun eps ↦ by
      ring
  simpa using Filter.Tendsto.congr' hrew.symm hmain

/-- The regularized finite-dimensional Kullback-Leibler sums converge to
the finite branch of the explicit lower semicontinuous hull. -/
private theorem regularized_kullbackLeibler_sum_tendsto
    {N : ℕ} {x y : Fin N → ℝ}
    (hy_nonneg : ∀ i, 0 ≤ y i)
    (hxy_zero : ∀ i, y i = 0 → x i = 0)
    (hx_nonneg : ∀ i, 0 < y i → 0 ≤ x i) :
    Filter.Tendsto (fun eps : ℝ ↦ ∑ i, (x i + eps ^ 2) * Real.log ((x i + eps ^ 2) / (y i + eps)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ i ∈ positiveScaleIndices x ∩ positiveScaleIndices y, x i * Real.log (x i / y i))) := by
  -- Split the coordinate limit according to whether the limiting denominator is positive
  -- or zero, then sum the limits over `Finset.univ`.
  have hcoord :
      ∀ i,
        Filter.Tendsto (fun eps : ℝ ↦ (x i + eps ^ 2) * Real.log ((x i + eps ^ 2) / (y i + eps)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (if 0 < y i then x i * Real.log (x i / y i) else 0)) := by
    intro i
    by_cases hyi : 0 < y i
    · -- Positive coordinates stay in the finite branch and are handled by continuity.
      simpa [hyi] using
        regularized_coordinate_term_tendsto_of_pos_denominator (hx_nonneg i hyi) hyi
    · have hyi_zero : y i = 0 := le_antisymm (le_of_not_gt hyi) (hy_nonneg i)
      have hxi_zero : x i = 0 := hxy_zero i hyi_zero
      -- Zero coordinates reduce to the scalar model `eps^2 * log eps`.
      have hrew :
          (fun eps : ℝ ↦ (x i + eps ^ 2) * Real.log ((x i + eps ^ 2) / (y i + eps))) =ᶠ[
            nhdsWithin 0 (Set.Ioi 0)] fun eps ↦ (eps ^ 2) * Real.log eps := by
        filter_upwards [self_mem_nhdsWithin] with eps heps
        have heps_pos : 0 < eps := heps
        have hdiv : (0 + eps ^ 2) / (0 + eps) = eps := by
          field_simp [heps_pos.ne']
          ring
        rw [hxi_zero, hyi_zero, hdiv]
        ring
      have hzero :
          Filter.Tendsto
            (fun eps : ℝ ↦ (x i + eps ^ 2) * Real.log ((x i + eps ^ 2) / (y i + eps)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        Filter.Tendsto.congr' hrew.symm regularized_zero_coordinate_tendsto
      simpa [hyi] using hzero
  have hsum_piecewise :
      Filter.Tendsto (fun eps : ℝ ↦
        ∑ i, (x i + eps ^ 2) * Real.log ((x i + eps ^ 2) / (y i + eps)))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ i, if 0 < y i then x i * Real.log (x i / y i) else 0)) := by
    exact tendsto_finset_sum Finset.univ (fun i _ ↦ hcoord i)
  let term : Fin N → ℝ := fun i ↦ x i * Real.log (x i / y i)
  have htarget :
      Finset.sum Finset.univ (fun i ↦ if 0 < y i then term i else 0) =
        Finset.sum (positiveScaleIndices x ∩ positiveScaleIndices y) term := by
    calc
      Finset.sum Finset.univ (fun i ↦ if 0 < y i then term i else 0)
          = Finset.sum (positiveScaleIndices y) term := by
              rw [positiveScaleIndices, Finset.sum_filter]
      _ = Finset.sum (positiveScaleIndices y) (fun i ↦ if 0 < x i then term i else 0) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hyi : 0 < y i := by
              simpa [positiveScaleIndices] using hi
            by_cases hxi : 0 < x i
            · simp [hxi]
            · have hxi_zero : x i = 0 := by
                exact le_antisymm (le_of_not_gt hxi) (hx_nonneg i hyi)
              simp [term, hxi, hxi_zero]
      _ = Finset.sum ((positiveScaleIndices y).filter (fun i ↦ 0 < x i)) term := by
            rw [Finset.sum_filter]
      _ = Finset.sum (positiveScaleIndices x ∩ positiveScaleIndices y) term := by
            have hfilter_eq :
                (positiveScaleIndices y).filter (fun i ↦ 0 < x i) = positiveScaleIndices x ∩ positiveScaleIndices y := by
              ext i
              simp [positiveScaleIndices, and_comm, and_left_comm, and_assoc]
            rw [hfilter_eq]
  rw [htarget] at hsum_piecewise
  simpa [term] using hsum_piecewise

/-- Any finite-height epigraph point of the explicit lower semicontinuous
formula lies in the closure of the epigraph of the original Kullback-Leibler divergence. -/
theorem mem_closure_relativeEntropy_epigraph
    {N : ℕ} {p : (Fin N → ℝ) × (Fin N → ℝ)} {ξ : ℝ}
    (hξ : relativeEntropyHull N p ≤ (ξ : EReal)) :
    (p, ξ) ∈ closure (_root_.realEpigraph (relativeEntropy N)) := by
  rcases p with ⟨x, y⟩
  rcases
    relativeEntropyHull_finite_branch_conditions
      (N := N) (x := x) (y := y) (ξ := ξ) hξ with
    ⟨hbranch, hy_nonneg, hxy_zero, hx_nonneg⟩
  let sigma : ℝ := ∑ i ∈ positiveScaleIndices x ∩ positiveScaleIndices y, x i * Real.log (x i / y i)
  have hsigma_le : sigma ≤ ξ := by
    -- On the finite branch, the hull value is the real cast of the explicit sum `sigma`.
    have hsigma_eq :
        (∑ i ∈ positiveScaleIndices x ∩ positiveScaleIndices y,
          (((x i) * Real.log (x i / y i) : ℝ) : EReal)) = ((sigma : ℝ) : EReal) := by
      simpa [sigma] using
        ereal_sum_coe (positiveScaleIndices x ∩ positiveScaleIndices y)
          (fun i ↦ x i * Real.log (x i / y i))
    rw [relativeEntropyHull_apply, if_pos hbranch, hsigma_eq] at hξ
    exact EReal.coe_le_coe_iff.mp hξ
  have hx_nonneg_all : ∀ i, 0 ≤ x i := by
    -- Every coordinate of `x` is nonnegative: either `y_i > 0` and the finite-branch condition
    -- gives it directly, or `y_i = 0` and then `x_i = 0`.
    intro i
    by_cases hyi : 0 < y i
    · exact hx_nonneg i hyi
    · have hyi_zero : y i = 0 := le_antisymm (le_of_not_gt hyi) (hy_nonneg i)
      simpa [hxy_zero i hyi_zero] using (show (0 : ℝ) ≤ 0 by norm_num)
  let xeps : ℝ → Fin N → ℝ := fun eps i ↦ x i + eps ^ 2
  let yeps : ℝ → Fin N → ℝ := fun eps i ↦ y i + eps
  let KLeps : ℝ → ℝ := fun eps ↦
    ∑ i, (x i + eps ^ 2) * Real.log ((x i + eps ^ 2) / (y i + eps))
  let zeta : ℝ → ℝ := fun eps ↦ KLeps eps + (ξ - sigma)
  have hKLeps_tendsto :
      Filter.Tendsto KLeps (nhdsWithin 0 (Set.Ioi 0)) (nhds sigma) := by
    -- The regularized coordinate sum converges to the explicit finite branch.
    simpa [KLeps] using
      regularized_kullbackLeibler_sum_tendsto
        (x := x) (y := y) hy_nonneg hxy_zero hx_nonneg
  have hzeta_tendsto : Filter.Tendsto zeta (nhdsWithin 0 (Set.Ioi 0)) (nhds ξ) := by
    -- The extra slack `ξ - sigma` shifts the limiting height from the minimal value `sigma` to
    -- the requested epigraph height `ξ`.
    have hconst :
        Filter.Tendsto (fun _ : ℝ ↦ ξ - sigma) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ξ - sigma)) := by
      exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_const_nhds
    simpa [zeta, sigma, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hKLeps_tendsto.add hconst
  have hxeps_tendsto : Filter.Tendsto xeps (nhdsWithin 0 (Set.Ioi 0)) (nhds x) := by
    -- The first variable is regularized by the quadratic perturbation `eps^2`.
    refine tendsto_pi_nhds.mpr ?_
    intro i
    dsimp [xeps]
    simpa [Pi.add_def, Pi.pow_def, id_def] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        ((continuous_const.add (continuous_id.pow 2)).tendsto 0))
  have hyeps_tendsto : Filter.Tendsto yeps (nhdsWithin 0 (Set.Ioi 0)) (nhds y) := by
    -- The second variable is regularized by the linear perturbation `eps`.
    refine tendsto_pi_nhds.mpr ?_
    intro i
    dsimp [yeps]
    simpa [Pi.add_def, id_def] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
        ((continuous_const.add continuous_id).tendsto 0))
  have hxyeps_tendsto :
      Filter.Tendsto (fun eps : ℝ ↦ (xeps eps, yeps eps))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (x, y)) := by
    exact hxeps_tendsto.prodMk_nhds hyeps_tendsto
  have hpath_tendsto :
      Filter.Tendsto (fun eps : ℝ ↦ ((xeps eps, yeps eps), zeta eps))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((x, y), ξ)) := by
    exact hxyeps_tendsto.prodMk_nhds hzeta_tendsto
  have hpath_mem :
      ∀ᶠ eps : ℝ in nhdsWithin 0 (Set.Ioi 0),
        ((xeps eps, yeps eps), zeta eps) ∈ _root_.realEpigraph (relativeEntropy N) := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    have heps_pos : 0 < eps := heps
    have hyeps_pos : ∀ i, 0 < yeps eps i := by
      intro i
      dsimp [yeps]
      linarith [hy_nonneg i]
    have hxeps_pos : ∀ i, 0 < xeps eps i := by
      intro i
      dsimp [xeps]
      exact add_pos_of_nonneg_of_pos (hx_nonneg_all i) (sq_pos_of_pos heps_pos)
    have hKLeps_formula :
        relativeEntropy N (xeps eps, yeps eps) = ((KLeps eps : ℝ) : EReal) := by
      rw [relativeEntropy_apply_of_pos N (xeps eps) (yeps eps) hxeps_pos hyeps_pos]
      exact ereal_sum_coe Finset.univ (fun i ↦ (x i + eps ^ 2) *
        Real.log ((x i + eps ^ 2) / (y i + eps)))
    have hzeta_ge : KLeps eps ≤ zeta eps := by
      dsimp [zeta]
      linarith [hsigma_le]
    rw [_root_.mem_realEpigraph, hKLeps_formula]
    exact_mod_cast hzeta_ge
  exact mem_closure_of_tendsto hpath_tendsto hpath_mem

/-- The lower semicontinuous envelope of relative entropy on pairs of real vectors is the
explicit hull that sums over common positive coordinates on its finite branch. -/
theorem lowerSemicontinuousEnvelope_relativeEntropy
    (N : ℕ) :
    lowerSemicontinuousEnvelope (relativeEntropy N) =
      relativeEntropyHull N := by
  -- The coordinate-divergence identification packages the explicit formula as a `Γ₀` function, so
  -- it is a lower semicontinuous minorant of the original divergence.
  have hcoord_mem_gammaZero :
      coordinatePhiDivergence N closed_relative_entropy_generator
        closed_relative_entropy_generator_mem_gammaZero.2.nonempty ∈
          Γ₀((Fin N → ℝ) × (Fin N → ℝ)) :=
    coordinatePhiDivergence_mem_gammaZero N closed_relative_entropy_generator
      closed_relative_entropy_generator_mem_gammaZero
  have hrewrite :
      (fun p ↦
        (coordinatePhiDivergence N closed_relative_entropy_generator
          closed_relative_entropy_generator_mem_gammaZero.2.nonempty p : EReal)) =
        relativeEntropyHull N := by
    funext p
    exact coordinatePhiDivergence_entropy_eq_hull N p
  have hHull_lsc : LowerSemicontinuous (relativeEntropyHull N) := by
    rw [← hrewrite]
    exact hcoord_mem_gammaZero.1
  have hHull_minorant :
      relativeEntropyHull N ∈
        {g : ((Fin N → ℝ) × (Fin N → ℝ)) → EReal |
          LowerSemicontinuous g ∧ g ≤ relativeEntropy N} := by
    exact ⟨hHull_lsc, relativeEntropyHull_le_relativeEntropy N⟩
  have hHull_le_envelope :
      relativeEntropyHull N ≤
        lowerSemicontinuousEnvelope (relativeEntropy N) := by
    exact (lowerSemicontinuousHull_isGreatest (relativeEntropy N)).2 hHull_minorant
  have hclosure_eq :
      closure (_root_.realEpigraph (relativeEntropy N)) =
        _root_.realEpigraph (lowerSemicontinuousEnvelope (relativeEntropy N)) := by
    exact (ERealFunction.epi_lowerSemicontinuousHull_eq_closure_epi
      (relativeEntropy N)).symm
  funext p
  apply le_antisymm
  · by_cases hp_top : relativeEntropyHull N p = ⊤
    · rw [hp_top]
      exact le_top
    · have hp_not_bot : relativeEntropyHull N p ≠ ⊥ :=
        relativeEntropyHull_ne_bot N p
      have hmem_closure :
          (p, (relativeEntropyHull N p).toReal) ∈
            closure (_root_.realEpigraph (relativeEntropy N)) := by
        apply mem_closure_relativeEntropy_epigraph
        exact EReal.le_coe_toReal hp_top
      have hmem_envelope :
          (p, (relativeEntropyHull N p).toReal) ∈
            _root_.realEpigraph (lowerSemicontinuousEnvelope (relativeEntropy N)) := by
        rw [← hclosure_eq]
        exact hmem_closure
      have henv_le_toReal :
          lowerSemicontinuousEnvelope (relativeEntropy N) p ≤
            (((relativeEntropyHull N p).toReal : ℝ) : EReal) := by
        exact _root_.mem_realEpigraph.mp hmem_envelope
      exact le_trans henv_le_toReal (EReal.coe_toReal_le hp_not_bot)
  · exact hHull_le_envelope p

end ERealFunction
