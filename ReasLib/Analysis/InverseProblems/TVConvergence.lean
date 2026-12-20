/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.TVSublevel
public import ReasLib.Analysis.InverseProblems.VariationalMinimizer
public import ReasLib.Analysis.Distribution.BoundedVariation.Compactness
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Sequences
import Mathlib.Tactic.NormNum

/-!
# Strong convergence of TV least-squares almost-minimizers

BV compactness gives strong Lᵖ subsequences in TV objective sublevels.
Lower semicontinuity and uniqueness identify the limit of almost-minimizers
whose objective errors vanish.
-/

public section

noncomputable section

namespace VariationalRegularization

variable {d : ℕ}

/-- Strong Lᵖ convergence preserves eventual upper bounds on the TV least-squares objective. -/
private theorem tvObjective_le_of_tendsto_of_eventually_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    {B : EReal}
    (u : ℕ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    {x : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (huB :
      ∀ᶠ n in Filter.atTop,
        tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K g α (u n) ≤ B) :
    tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α x ≤ B := by
  exact ((tvRegularizedLeastSquares_lowerSemicontinuous K g hα).isClosed_preimage B).mem_of_tendsto
    hu huB

/-- The dimension ratio d / (d - 1) gives the strict critical exponent bound,
using the infinite endpoint in dimension one. -/
private theorem lt_criticalExponent_of_lt_ratio
    {p : ENNReal}
    (hp_lt : p < ((d : ENNReal) / ((d - 1 : ℕ) : ENNReal))) :
    p < BVCompactness.criticalExponent d := by
  by_cases hd1 : d = 1
  · have hp_top : p < (⊤ : ENNReal) := by
      simpa [hd1] using hp_lt
    subst hd1
    simpa only [BVCompactness.criticalExponent_one] using hp_top
  · simpa [BVCompactness.criticalExponent_eq_div_of_ne_one (d := d) hd1] using hp_lt

/-- If the unique TV least-squares minimizer has value ⊤, every feasible point
coincides with it. -/
private theorem eq_tvMinimizer_of_mem_of_objective_eq_top
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (h_tv_unique : IsUniqueTvRegularizedMinimizer C K g α fAlpha)
    (hFtop : tvRegularizedLeastSquaresPullback
      (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) K g α fAlpha = ⊤)
    {y : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hy : y ∈ C) :
    y = fAlpha := by
  apply h_tv_unique.eq
  refine IsTvRegularizedMinimizer.ofMemAndIsMinOn hy ?_
  intro z hz
  let F := tvRegularizedLeastSquaresPullback
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out)) K g α
  change F y ≤ F z
  have hzTop : F fAlpha ≤ F z := h_tv_solution.isMinOn hz
  change F fAlpha = ⊤ at hFtop
  rw [hFtop] at hzTop
  exact le_trans le_top hzTop

/-- A strong Lᵖ limit of eventually feasible TV almost-minimizers with vanishing
real objective error equals the unique constrained minimizer. -/
lemma eq_tvMinimizer_of_tendsto_of_eventually_gap
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (hC_closed : IsClosed C)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (h_tv_solution : IsTvRegularizedMinimizer C K g α fAlpha)
    (h_tv_unique : IsUniqueTvRegularizedMinimizer C K g α fAlpha)
    (u : ℕ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    {x : MeasureTheory.Lp ℝ p (domainMeasure Ω)}
    (hu : Filter.Tendsto u Filter.atTop (nhds x))
    (hu_mem : ∀ᶠ n in Filter.atTop, u n ∈ C)
    (δ : ℕ → ℝ)
    (hδ : Filter.Tendsto δ Filter.atTop (nhds 0))
    (hgap :
      ∀ᶠ n in Filter.atTop,
        tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K g α (u n) ≤
          tvRegularizedLeastSquaresPullback
            (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
              (show (1 : ENNReal) ≤ p from Fact.out)) K g α fAlpha + (((δ n : ℝ) : EReal))) :
    x = fAlpha := by
  let F := tvRegularizedLeastSquaresPullback
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out)) K g α
  have hxC : x ∈ C := hC_closed.mem_of_tendsto hu hu_mem
  have hδE : Filter.Tendsto (fun n ↦ (δ n : EReal)) Filter.atTop (nhds ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto 0).comp hδ
  let bound : ℕ → EReal := (fun z : EReal × EReal ↦ z.1 + z.2) ∘
    (fun n ↦ (F fAlpha, (δ n : EReal)))
  have hpair : Filter.Tendsto (fun n ↦ (F fAlpha, (δ n : EReal))) Filter.atTop
      (nhds (F fAlpha, ((0 : ℝ) : EReal))) :=
    tendsto_const_nhds.prodMk_nhds hδE
  have hadd := EReal.continuousAt_add (p := (F fAlpha, ((0 : ℝ) : EReal)))
    (Or.inr (EReal.coe_ne_bot 0)) (Or.inr (EReal.coe_ne_top 0))
  have hupper₀ : Filter.Tendsto bound Filter.atTop (nhds (F fAlpha + ((0 : ℝ) : EReal))) :=
    hadd.tendsto.comp hpair
  rw [EReal.coe_zero, add_zero] at hupper₀
  have h_lower : LowerSemicontinuous F := tvRegularizedLeastSquares_lowerSemicontinuous K g hα
  have hx : F x ≤ F fAlpha := by
    by_contra! hlt
    obtain ⟨r, hr₁, hr₂⟩ := exists_between hlt
    have hbelow : ∀ᶠ n in Filter.atTop, bound n < r := hupper₀.eventually (Iio_mem_nhds hr₁)
    have habove : ∀ᶠ n in Filter.atTop, r < F (u n) := hu.eventually (h_lower x r hr₂)
    have hgap' : ∀ᶠ n in Filter.atTop, F (u n) ≤ bound n := hgap
    obtain ⟨n, hn₁, hn₂, hn₃⟩ := (hbelow.and (habove.and hgap')).exists
    exact (not_lt_of_ge hn₃) (hn₁.trans hn₂)
  have hmin : IsMinOn F C x := by
    intro z hz
    have hle : F fAlpha ≤ F z := h_tv_solution.isMinOn hz
    exact hx.trans hle
  exact h_tv_unique.eq (IsTvRegularizedMinimizer.ofMemAndIsMinOn
    (K := K) (datum := g) (α := α) hxC hmin)

/-- On a bounded open domain with bounded BV extension, an eventually feasible
sequence eventually in a TV least-squares sublevel at positive weight has a strictly
increasing strong Lᵖ subsequence when its L¹ tail is BV-bounded and p is strictly
subcritical. Its limit lies in the closed constraint and the same sublevel. -/
lemma exists_subseq_tendsto_of_tvSublevel
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp_lt : p < ((d : ENNReal) / ((d - 1 : ℕ) : ENNReal)))
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω)))
    (hC_closed : IsClosed C)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (α : ℝ)
    (hα : 0 < α)
    (B : EReal)
    (u : ℕ → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (hTail :
      ∃ N : ℕ,
        IsBVBounded
          {w : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) |
            ∃ n : ℕ, N ≤ n ∧ w = (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
              (show (1 : ENNReal) ≤ p from Fact.out)) (u n)})
    (hu :
      ∀ᶠ n in Filter.atTop,
        u n ∈ C ∧
          tvRegularizedLeastSquaresPullback
            (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
              (show (1 : ENNReal) ≤ p from Fact.out)) K g α (u n) ≤ B) :
    ∃ x : MeasureTheory.Lp ℝ p (domainMeasure Ω), ∃ ψ : ℕ → ℕ,
      x ∈ C ∧
        tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K g α x ≤ B ∧
        StrictMono ψ ∧
        Filter.Tendsto (u ∘ ψ) Filter.atTop (nhds x) := by
  rcases hTail with ⟨N, hT⟩
  let T : Set (MeasureTheory.Lp ℝ 1 (domainMeasure Ω)) :=
    {w : MeasureTheory.Lp ℝ 1 (domainMeasure Ω) |
      ∃ n : ℕ, N ≤ n ∧ w = (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
        (show (1 : ENNReal) ≤ p from Fact.out)) (u n)}
  let S : Set (BV Ω) := {v : BV Ω | v.toL1 ∈ T}
  rcases hT.norm_add_totalVariation_le with ⟨M, hM⟩
  have hS :
      IsBVBounded (BV.toL1 '' S) := by
    -- Passing from BV lifts back to their `L¹(Ω)` representatives only shrinks the tail image.
    refine IsBVBounded.mono hT ?_
    rintro _ ⟨v, hvS, rfl⟩
    exact hvS
  have hp_crit : p < BVCompactness.criticalExponent d := by
    exact lt_criticalExponent_of_lt_ratio (d := d) hp_lt
  let emb : BV Ω → MeasureTheory.Lp ℝ p (domainMeasure Ω) :=
    BVCompactness.toSubcriticalLp hd hΩ hp_crit
  have hcompact :
      IsCompact (closure (emb '' S)) := by
    change IsCompact (closure (BVCompactness.toSubcriticalLp hd hΩ hp_crit '' S))
    rw [← BVCompactness.subcriticalLpImage_eq_image hd hΩ hp_crit S]
    exact BVCompactness.isCompact_closure_subcriticalLpImage hd hΩ S hS hp_crit
  have hu_closure :
      ∀ᶠ n in Filter.atTop, u n ∈ closure (emb '' S) := by
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hwT : (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out)) (u n) ∈ T := by
      exact ⟨n, hn, rfl⟩
    have hwBV : IsBV (Ω := Ω) ((MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out)) (u n)) := by
      -- The BV-boundedness estimate gives the finite `‖·‖ + TV` witness needed for `BV.ofLp`.
      exact (isBV_iff (Ω := Ω) _).2 <|
        lt_of_le_of_lt (hM hwT) (by exact EReal.coe_lt_top M)
    let v : BV Ω := BV.ofLp (Ω := Ω) ((MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out)) (u n)) hwBV
    have hvS : v ∈ S := by
      simpa [S, v, BV.ofLp_toL1] using hwT
    have huv : emb v = u n := by
      change BVCompactness.toSubcriticalLp hd hΩ hp_crit v = u n
      rw [← BVCompactness.toLp_eq_toSubcriticalLp hd hΩ hp_crit v]
      exact BVCompactness.toLp_ofLp_inclusion hd hΩ (le_of_lt hp_crit) (u n) hwBV
    exact subset_closure ⟨v, hvS, huv⟩
  obtain ⟨x, _hxcl, ψ, hψmono, hψtendsto⟩ :=
    hcompact.tendsto_subseq' hu_closure.frequently
  have huψ :
      ∀ᶠ n in Filter.atTop,
        u (ψ n) ∈ C ∧
          tvRegularizedLeastSquaresPullback
            (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
              (show (1 : ENNReal) ≤ p from Fact.out)) K g α (u (ψ n)) ≤ B := by
    exact hψmono.tendsto_atTop.eventually hu
  have hxC : x ∈ C :=
    hC_closed.mem_of_tendsto hψtendsto (huψ.mono fun _ hn ↦ hn.1)
  have hxB :
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α x ≤ B := by
    -- Lower semicontinuity of the exact objective passes the eventual exact-sublevel bound
    -- to the subsequential limit.
    exact tvObjective_le_of_tendsto_of_eventually_le
      (Ω := Ω) (p := p) K g α hα (u ∘ ψ) hψtendsto
      (huψ.mono fun _ hn ↦ hn.2)
  exact ⟨x, ψ, hxC, hxB, hψmono, hψtendsto⟩

/-- On a bounded open domain with bounded BV extension, a countably generated
family of eventually feasible TV almost-minimizers converges strongly in strictly
subcritical Lᵖ to the unique exact minimizer if the real objective gap tends to zero,
the TV weight is positive, the mean-value TV Poincaré inequality holds, and the
forward map is nonzero on the constant one. -/
theorem tendsto_tvMinimizer_of_eventually_gap
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))}
    {p : ENNReal} [Fact ((1 : ENNReal) ≤ p)]
    [MeasureTheory.IsFiniteMeasure (domainMeasure Ω)]
    (hd : 1 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    [HasBoundedBVExtension Ω]
    (hp_lt : p < ((d : ENNReal) / ((d - 1 : ℕ) : ENNReal)))
    (C : Set (MeasureTheory.Lp ℝ p (domainMeasure Ω))) (hC_closed : IsClosed C)
    (K : MeasureTheory.Lp ℝ p (domainMeasure Ω) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (domainMeasure Ω))
    (g : MeasureTheory.Lp ℝ 2 (domainMeasure Ω)) (α : ℝ) (hα : 0 < α)
    (hK_one : K (MeasureTheory.Lp.const p (domainMeasure Ω) (1 : ℝ)) ≠ 0)
    (h_poincare : HasLpTVPoincare Ω p)
    (fAlpha : MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (h_tv_unique : IsUniqueTvRegularizedMinimizer C K g α fAlpha)
    (u : ι → MeasureTheory.Lp ℝ p (domainMeasure Ω))
    (δ : ι → ℝ)
    (hδ : Filter.Tendsto δ l (nhds 0))
    (hgap : ∀ᶠ t in l, u t ∈ C ∧
      tvRegularizedLeastSquaresPullback
        (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
          (show (1 : ENNReal) ≤ p from Fact.out)) K g α (u t) ≤
        tvRegularizedLeastSquaresPullback
          (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
            (show (1 : ENNReal) ≤ p from Fact.out)) K g α fAlpha + (δ t : EReal)) :
    Filter.Tendsto u l (nhds fAlpha) := by
  let F := tvRegularizedLeastSquaresPullback
    (MeasureTheory.Lp.inclusion (domainMeasure Ω) (p' := 1)
      (show (1 : ENNReal) ≤ p from Fact.out)) K g α
  by_cases hFtop : F fAlpha = ⊤
  · have heq : u =ᶠ[l] fun _ ↦ fAlpha := hgap.mono fun _ ht ↦
      eq_tvMinimizer_of_mem_of_objective_eq_top C K g α fAlpha
        h_tv_unique.minimizer h_tv_unique hFtop ht.1
    exact Filter.Tendsto.congr' heq.symm tendsto_const_nhds
  · refine Filter.tendsto_of_subseq_tendsto fun ts hts ↦ ?_
    have hsGap := hts.eventually hgap
    have hsδ := hδ.comp hts
    have hsmall : ∀ᶠ n in Filter.atTop, δ (ts n) < 1 :=
      hsδ.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have huB : ∀ᶠ n in Filter.atTop, u (ts n) ∈ C ∧ F (u (ts n)) ≤ F fAlpha + 1 := by
      filter_upwards [hsGap, hsmall] with n hn hs
      have herr : (δ (ts n) : EReal) ≤ 1 := by exact_mod_cast hs.le
      exact ⟨hn.1, hn.2.trans (add_le_add le_rfl herr)⟩
    have hB : F fAlpha + 1 < ⊤ := EReal.add_lt_top hFtop
      (by simpa only [EReal.coe_one] using EReal.coe_ne_top (1 : ℝ))
    have hsub := huB.mono fun _ hn ↦ hn.2
    have hL1 := eventually_norm_l1_le_of_tvSublevel h_poincare K g α hα hK_one
      (F fAlpha + 1) hB (u ∘ ts) hsub
    have hTail := exists_isBVBounded_tail_of_tvSublevel K g α hα (F fAlpha + 1) hB
      (u ∘ ts) hL1 hsub
    obtain ⟨x, ψ, _, _, hψ, hlim⟩ := exists_subseq_tendsto_of_tvSublevel
      hd hΩ hp_lt C hC_closed K g α hα (F fAlpha + 1) (u ∘ ts) hTail huB
    have hψgap := hψ.tendsto_atTop.eventually hsGap
    have hx := eq_tvMinimizer_of_tendsto_of_eventually_gap C hC_closed K g α hα fAlpha
      h_tv_unique.minimizer h_tv_unique (fun n ↦ u (ts (ψ n))) hlim (hψgap.mono fun _ hn ↦ hn.1)
      (fun n ↦ δ (ts (ψ n))) (hsδ.comp hψ.tendsto_atTop) (hψgap.mono fun _ hn ↦ hn.2)
    exact ⟨ψ, hx ▸ hlim⟩

end VariationalRegularization
