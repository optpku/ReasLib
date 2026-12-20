/-
Source: https://github.com/YuanheZ/lean-stat-learning-theory
Project credit: https://github.com/optpku/ReasBook
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.Convex.AffineMinorant
public import ReasLib.MeasureTheory.Integral.Affine
import ReasLib.Analysis.Convex.Separation

/-!
# Jensen's inequality for integrals

For an integrable finite-dimensional random vector taking values
almost surely in a convex set, a real convex function at its
expectation is bounded above by the signed integral of the
composition. A supporting affine minorant on a convex set of
full probability also bounds the negative part by an integrable
function.

For a proper lower semicontinuous convex function on the real line,
the module gives a Jensen inequality for averages over a finite
nonzero measure when the average lies in the interior of the
effective domain and the composition is integrable there.

The Bochner integral form for concave functions allows a convex domain that need
not be closed, with continuity within the domain at the mean.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace ConcaveOn

open scoped Topology

/-- Jensen's inequality for a real-valued concave function on a possibly nonclosed convex
domain in a real Banach space. If `f` takes values in the domain almost everywhere under a
probability measure, and both `f` and `g ∘ f` are Bochner integrable, the mean of `g ∘ f`
is at most `g` at the mean of `f`. Taking the closure of the hypograph allows continuity
within the domain at the mean to suffice. -/
theorem le_map_integral_of_continuousWithinAt
    {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Set E} {g : E → ℝ} {f : Ω → E}
    (hg : ConcaveOn ℝ s g)
    (hgc : ContinuousWithinAt g s (∫ x, f x ∂μ))
    (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hfi : Integrable f μ)
    (hgi : Integrable (g ∘ f) μ) :
    (∫ x, g (f x) ∂μ) ≤ g (∫ x, f x ∂μ) := by
  let hypograph : Set (E × ℝ) := {p | p.1 ∈ s ∧ p.2 ≤ g p.1}
  have hhyp_conv : Convex ℝ hypograph := by
    simpa [hypograph] using hg.convex_hypograph
  have hpair_ae : ∀ᵐ x ∂μ, (f x, g (f x)) ∈ hypograph := by
    filter_upwards [hfs] with x hx
    exact ⟨hx, le_rfl⟩
  have hpair_int : Integrable (fun x => (f x, g (f x))) μ :=
    hfi.prodMk hgi
  have hclosure :
      (∫ x, (f x, g (f x)) ∂μ) ∈ closure hypograph := by
    exact hhyp_conv.closure.integral_mem isClosed_closure
      (hpair_ae.mono fun _ hx => subset_closure hx) hpair_int
  have hpair_eq :
      (∫ x, (f x, g (f x)) ∂μ) =
        (∫ x, f x ∂μ, ∫ x, g (f x) ∂μ) :=
    integral_pair hfi hgi
  rw [hpair_eq] at hclosure
  by_contra hnot
  have hlt : g (∫ x, f x ∂μ) < ∫ x, g (f x) ∂μ :=
    lt_of_not_ge hnot
  let m : ℝ := (g (∫ x, f x ∂μ) + ∫ x, g (f x) ∂μ) / 2
  have hgxm : g (∫ x, f x ∂μ) < m := by
    dsimp [m]
    linarith
  have hmy : m < ∫ x, g (f x) ∂μ := by
    dsimp [m]
    linarith
  have hcont_eventually :
      {z : E | g z < m} ∈ 𝓝[s] (∫ x, f x ∂μ) :=
    hgc (isOpen_Iio.mem_nhds hgxm)
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hcont_eventually with
    ⟨U, hU, hUs⟩
  let V : Set (E × ℝ) := U ×ˢ Set.Ioi m
  have hV_nhds : V ∈ 𝓝 (∫ x, f x ∂μ, ∫ x, g (f x) ∂μ) :=
    prod_mem_nhds hU (isOpen_Ioi.mem_nhds hmy)
  have hV_disjoint : Disjoint V hypograph := by
    rw [Set.disjoint_left]
    intro p hpV hph
    have hgm : g p.1 < m := hUs ⟨hpV.1, hph.1⟩
    have hmp : m < p.2 := hpV.2
    have hple : p.2 ≤ g p.1 := hph.2
    linarith
  have hV_inter_nonempty : (V ∩ hypograph).Nonempty :=
    mem_closure_iff_nhds.mp hclosure V hV_nhds
  rcases hV_inter_nonempty with ⟨p, hpV, hph⟩
  exact hV_disjoint.le_bot ⟨hpV, hph⟩

end ConcaveOn

namespace ConvexOn

universe u
variable {Ω : Type u} [MeasurableSpace Ω]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An integrable affine lower bound controls the negative-part lower integral of `φ ∘ X`. -/
private lemma lintegral_neg_comp_lt_top_of_affine_lower_bound {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Set F} {X : Ω → F} {φ : F → ℝ}
    {a : F →ᵃ[ℝ] ℝ} (hXG : ∀ᵐ ω ∂P, X ω ∈ G)
    (ha_lower : ∀ x ∈ G, a x ≤ φ x) (ha_int : Integrable (fun ω ↦ a (X ω)) P) :
    (∫⁻ ω, ENNReal.ofReal (-φ (X ω)) ∂P) < ⊤ := by
  have hneg_int : Integrable (fun ω ↦ -a (X ω)) P := ha_int.neg
  have hbound : ∀ᵐ ω ∂P, ENNReal.ofReal (-φ (X ω)) ≤ ENNReal.ofReal (-a (X ω)) := by
    filter_upwards [hXG] with ω hω
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (ha_lower _ hω))
  exact lt_of_le_of_lt (lintegral_mono_ae hbound) hneg_int.lintegral_lt_top

/-- A touching affine minorant bounds the signed lower-integral difference from below. -/
private lemma ereal_jensen_ge_of_affine_lower_bound {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Set F} {X : Ω → F} {φ : F → ℝ} {a : F →ᵃ[ℝ] ℝ}
    (hXG : ∀ᵐ ω ∂P, X ω ∈ G) (ha_lower : ∀ x ∈ G, a x ≤ φ x)
    (ha_eq : a (P[X]) = φ (P[X])) (ha_int : Integrable (fun ω ↦ a (X ω)) P)
    (ha_expect : P[fun ω ↦ a (X ω)] = a (P[X])) :
    (((∫⁻ ω, ENNReal.ofReal (φ (X ω)) ∂P) : EReal) -
        ((∫⁻ ω, ENNReal.ofReal (-φ (X ω)) ∂P) : EReal)) ≥
      (φ (P[X]) : EReal) := by
  have hlower : ∀ᵐ ω ∂P, a (X ω) ≤ φ (X ω) := by
    filter_upwards [hXG] with ω hω
    exact ha_lower _ hω
  have hpos : ∀ᵐ ω ∂P, ENNReal.ofReal (a (X ω)) ≤ ENNReal.ofReal (φ (X ω)) := by
    filter_upwards [hlower] with ω hω
    exact ENNReal.ofReal_le_ofReal hω
  have hneg : ∀ᵐ ω ∂P, ENNReal.ofReal (-φ (X ω)) ≤ ENNReal.ofReal (-a (X ω)) := by
    filter_upwards [hlower] with ω hω
    exact ENNReal.ofReal_le_ofReal (neg_le_neg hω)
  have hmain :
      (((∫⁻ ω, ENNReal.ofReal (a (X ω)) ∂P) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-a (X ω)) ∂P) : EReal)) ≤
        (((∫⁻ ω, ENNReal.ofReal (φ (X ω)) ∂P) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-φ (X ω)) ∂P) : EReal)) := by
    exact EReal.sub_le_sub
      (by exact_mod_cast lintegral_mono_ae hpos)
      (by exact_mod_cast lintegral_mono_ae hneg)
  have hident :
      (((∫⁻ ω, ENNReal.ofReal (a (X ω)) ∂P) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-a (X ω)) ∂P) : EReal)) =
        (∫ ω, a (X ω) ∂P : ℝ) := by
    have hpos_ne_top : (∫⁻ ω, ENNReal.ofReal (a (X ω)) ∂P) ≠ ⊤ := ha_int.lintegral_lt_top.ne
    have hneg_int : Integrable (fun ω ↦ -a (X ω)) P := ha_int.neg
    have hneg_ne_top : (∫⁻ ω, ENNReal.ofReal (-a (X ω)) ∂P) ≠ ⊤ := hneg_int.lintegral_lt_top.ne
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part ha_int]
    rw [← EReal.coe_ennreal_toReal hpos_ne_top, ← EReal.coe_ennreal_toReal hneg_ne_top]
    norm_num
  calc
    (φ (P[X]) : EReal) = (a (P[X]) : EReal) := by simp [ha_eq]
    _ = (∫ ω, a (X ω) ∂P : ℝ) := by simp [ha_expect]
    _ = (((∫⁻ ω, ENNReal.ofReal (a (X ω)) ∂P) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-a (X ω)) ∂P) : EReal)) := hident.symm
    _ ≤ (((∫⁻ ω, ENNReal.ofReal (φ (X ω)) ∂P) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-φ (X ω)) ∂P) : EReal)) := hmain

variable [FiniteDimensional ℝ F]

/-- A real-valued affine functional of an integrable random vector in a finite-dimensional
real normed space is integrable. -/
private lemma integrable_affine_comp_of_integrable {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → F} (hX : Integrable X P) (a : F →ᵃ[ℝ] ℝ) :
    Integrable (fun ω ↦ a (X ω)) P := by
  let L : F →L[ℝ] ℝ :=
    { toLinearMap := a.linear
      cont := a.linear.continuous_of_finiteDimensional }
  have hdecomp : (fun ω ↦ a (X ω)) = fun ω ↦ L (X ω) + a 0 := by
    funext ω
    have := congrArg (fun f : F → ℝ ↦ f (X ω)) a.decomp
    simpa [L] using this
  rw [hdecomp]
  exact (L.integrable_comp hX).add (integrable_const (a 0))

/-- Under a probability measure, applying a real-valued affine functional to the expectation
of an integrable finite-dimensional random vector gives the expectation of its affine image. -/
private lemma affine_expectation_eq_expectation_apply {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → F} (hX : Integrable X P) (a : F →ᵃ[ℝ] ℝ) :
    P[fun ω ↦ a (X ω)] = a (P[X]) := by
  let L : F →L[ℝ] ℝ :=
    { toLinearMap := a.linear
      cont := a.linear.continuous_of_finiteDimensional }
  have hdecomp : (fun ω ↦ a (X ω)) = fun ω ↦ L (X ω) + a 0 := by
    funext ω
    have := congrArg (fun f : F → ℝ ↦ f (X ω)) a.decomp
    simpa [L] using this
  rw [hdecomp, integral_add (L.integrable_comp hX) (integrable_const (a 0)),
    L.integral_comp_comm hX, integral_const, probReal_univ, one_smul]
  have := congrArg (fun f : F → ℝ ↦ f (P[X])) a.decomp
  simpa [L] using this.symm

/-- The expectation of an integrable random vector taking values almost surely in a convex
set lies in the closure of that set. -/
private lemma expectation_mem_closure_of_ae_mem_convex
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set F} {X : Ω → F}
    (hX : Integrable X P) (hXG : ∀ᵐ ω ∂P, X ω ∈ G) (hG : Convex ℝ G) :
    P[X] ∈ closure G := by
  simpa using
    hG.closure.integral_mem isClosed_closure
      (hXG.mono fun ω hω ↦ subset_closure hω) hX

/-- If the barycenter of an integrable random vector in a convex set lies outside its
intrinsic interior, it lies in the intrinsic frontier. -/
private lemma expectation_mem_intrinsicFrontier_of_not_mem_intrinsicInterior
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set F} {X : Ω → F}
    (hX : Integrable X P) (hXG : ∀ᵐ ω ∂P, X ω ∈ G) (hG : Convex ℝ G)
    (hm : P[X] ∉ intrinsicInterior ℝ G) :
    P[X] ∈ intrinsicFrontier ℝ G := by
  have hclosure : P[X] ∈ closure G := expectation_mem_closure_of_ae_mem_convex hX hXG hG
  rw [← closure_sdiff_intrinsicInterior G]
  exact ⟨hclosure, hm⟩

/-- A nonnegative affine gap with zero expectation vanishes almost surely, so the random
vector lies almost surely in the exposed slice. -/
private lemma ae_mem_exposedAffineSlice_of_affine_gap_zero
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set F} {X : Ω → F}
    {m : F} {a : F →ᵃ[ℝ] ℝ} (hX : Integrable X P) (hXG : ∀ᵐ ω ∂P, X ω ∈ G)
    (ha_ge : ∀ x ∈ G, a m ≤ a x) (ha_expect : P[fun ω ↦ a (X ω)] = a m) :
    ∀ᵐ ω ∂P, X ω ∈ {x | x ∈ G ∧ a x = a m} := by
  let Z : Ω → ℝ := fun ω ↦ a (X ω) - a m
  have hZ_int : Integrable Z P := by
    -- the affine gap is the difference of an integrable affine image and a
    -- constant function.
    dsimp [Z]
    exact (integrable_affine_comp_of_integrable hX a).sub (integrable_const (a m))
  have hZ_nonneg : 0 ≤ᵐ[ P] Z := by
    -- the exposed-slice hypothesis makes the affine gap pointwise nonnegative on
    -- the essential range of `X`.
    filter_upwards [hXG] with ω hω
    dsimp [Z]
    linarith [ha_ge (X ω) hω]
  have hZ_integral : ∫ ω, Z ω ∂P = 0 := by
    -- subtract the constant `a m` from the affine expectation identity.
    dsimp [Z]
    rw [integral_sub (integrable_affine_comp_of_integrable hX a) (integrable_const (a m))]
    rw [ha_expect, integral_const, probReal_univ, one_smul, sub_self]
  have hZ_zero : Z =ᵐ[ P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hZ_nonneg hZ_int).mp hZ_integral
  filter_upwards [hXG, hZ_zero] with ω hω hω_zero
  refine ⟨hω, ?_⟩
  dsimp [Z] at hω_zero
  linarith

/-- A nonempty affine level slice with a strict witness outside it has smaller affine-span
direction finrank than the original carrier. -/
private lemma zeroSlice_finrankDrop_of_contact_strict_separator
    {G : Set F} {m : F} {a : F →ᵃ[ℝ] ℝ}
    (hcontact : ∃ x ∈ G, a x = a m) (hstrict : ∃ y ∈ G, a m < a y) :
    let K := {x | x ∈ G ∧ a x = a m}
    Module.finrank ℝ ↥(affineSpan ℝ K).direction <
      Module.finrank ℝ ↥(affineSpan ℝ G).direction := by
  classical
  let K : Set F := {x | x ∈ G ∧ a x = a m}
  have hKsub : K ⊆ G := by
    intro x hx
    exact hx.1
  have hKle : affineSpan ℝ K ≤ affineSpan ℝ G := affineSpan_mono (k := ℝ) hKsub
  let level : AffineSubspace ℝ F := (affineSpan ℝ ({a m} : Set ℝ)).comap a
  have hKlevel : affineSpan ℝ K ≤ level := by
    rw [affineSpan_le]
    intro x hx
    change a x ∈ affineSpan ℝ ({a m} : Set ℝ)
    exact mem_affineSpan ℝ (by simpa using hx.2)
  have hlt : affineSpan ℝ K < affineSpan ℝ G := by
    refine lt_of_le_of_ne hKle ?_
    intro hEq
    rcases hstrict with ⟨y, hyG, hylt⟩
    have hy_span : y ∈ affineSpan ℝ G := subset_affineSpan ℝ G hyG
    have hy_level : y ∈ level := by
      have : y ∈ affineSpan ℝ K := by simpa [hEq] using hy_span
      exact hKlevel this
    rw [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton] at hy_level
    exact (ne_of_gt hylt) hy_level
  rcases hcontact with ⟨x, hxG, hxEq⟩
  have hKne : K.Nonempty := ⟨x, ⟨hxG, hxEq⟩⟩
  have hSpanKne : ((affineSpan ℝ K : AffineSubspace ℝ F) : Set F).Nonempty :=
    hKne.mono (subset_affineSpan ℝ K)
  have hdir_lt :=
    AffineSubspace.direction_lt_of_nonempty (k := ℝ) hlt hSpanKne
  simpa [K] using Submodule.finrank_lt_finrank_of_lt hdir_lt

/-- The finrank of the direction of the affine span of `G`. -/
private noncomputable abbrev carrierRank (G : Set F) : ℕ :=
  Module.finrank ℝ ↥(affineSpan ℝ G).direction

/-- Strong induction on an upper bound for the affine-span direction finrank produces a
convex subcarrier containing the random vector almost surely, with a touching affine minorant
at the expectation. -/
private lemma affine_minorant_touching_expectation_on_carrier_of_finrank_le
    {P : Measure Ω} [IsProbabilityMeasure P] (d : ℕ) {G : Set F} {X : Ω → F}
    {φ : F → ℝ} (hRank : carrierRank G ≤ d) (hX : Integrable X P)
    (hXG : ∀ᵐ ω ∂P, X ω ∈ G) (hφ : ConvexOn ℝ G φ) :
    ∃ K : Set F, K ⊆ G ∧ Convex ℝ K ∧
      (∀ᵐ ω ∂P, X ω ∈ K) ∧
      ∃ a : F →ᵃ[ℝ] ℝ, (∀ x ∈ K, a x ≤ φ x) ∧ a (P[X]) = φ (P[X]) := by
  let Q : ℕ → Prop := fun d =>
    ∀ (G : Set F) (X : Ω → F) (φ : F → ℝ),
      carrierRank G ≤ d →
        Integrable X P →
          (∀ᵐ ω ∂P, X ω ∈ G) →
            ConvexOn ℝ G φ →
              ∃ K : Set F, K ⊆ G ∧ Convex ℝ K ∧
                (∀ᵐ ω ∂P, X ω ∈ K) ∧
                ∃ a : F →ᵃ[ℝ] ℝ, (∀ x ∈ K, a x ≤ φ x) ∧ a (P[X]) = φ (P[X])
  have hmain : ∀ d : ℕ, Q d := by
    intro d
    refine Nat.strong_induction_on d ?_
    intro d ih G X φ hRank hX hXG hφ
    by_cases hm : P[X] ∈ intrinsicInterior ℝ G
    · -- once the barycenter is already in the intrinsic interior, the previously
      -- constructed supporting affine minorant works on the whole carrier.
      obtain ⟨a, ha_lower, ha_eq⟩ :=
        hφ.exists_affineMinorant_touch_of_mem_intrinsicInterior hm
      exact ⟨G, subset_rfl, hφ.1, hXG, a, ha_lower, ha_eq⟩
    · have hm_frontier : P[X] ∈ intrinsicFrontier ℝ G :=
        expectation_mem_intrinsicFrontier_of_not_mem_intrinsicInterior hX hXG hφ.1 hm
      obtain ⟨a, ha_ge, hstrict⟩ :=
        hφ.1.exists_affineSeparator_of_mem_intrinsicFrontier hm_frontier
      let K : Set F := {x | x ∈ G ∧ a x = a (P[X])}
      have ha_expect : P[fun ω ↦ a (X ω)] = a (P[X]) :=
        affine_expectation_eq_expectation_apply hX a
      have hXK : ∀ᵐ ω ∂P, X ω ∈ K := by
        -- the affine gap is nonnegative on `G` and has zero expectation, so the
        -- random vector collapses almost surely onto the exposed slice.
        simpa [K] using ae_mem_exposedAffineSlice_of_affine_gap_zero hX hXG ha_ge ha_expect
      have hKsub : K ⊆ G := by
        intro x hx
        exact hx.1
      have hKconv : Convex ℝ K := by
        have hlevel : Convex ℝ (a ⁻¹' ({a (P[X])} : Set ℝ)) :=
          (convex_singleton (a (P[X]))).affine_preimage a
        exact hφ.1.inter hlevel
      have hKcontact : ∃ x ∈ G, a x = a (P[X]) := by
        rcases hXK.exists with ⟨ω, hω⟩
        exact ⟨X ω, hω.1, hω.2⟩
      have hKdrop : carrierRank K < carrierRank G := by
        -- the exposed slice is a proper affine section because the separator is
        -- strict at some point of `G`.
        simpa [carrierRank, K] using
          zeroSlice_finrankDrop_of_contact_strict_separator
            (m := P[X]) (a := a) hKcontact hstrict
      have hφK : ConvexOn ℝ K φ := by
        -- the recursive call only needs convexity on the slice, which is
        -- inherited from the ambient carrier by subset restriction.
        exact hφ.subset hKsub hKconv
      have hKlt : carrierRank K < d := lt_of_lt_of_le hKdrop hRank
      -- Recurse on the smaller exposed slice.
      obtain ⟨L, hLK, hLconv, hXL, b, hb_lower, hb_eq⟩ :=
        ih (carrierRank K) hKlt K X φ le_rfl hX hXK hφK
      exact ⟨L, Set.Subset.trans hLK hKsub, hLconv, hXL, b, hb_lower, hb_eq⟩
  exact hmain d G X φ hRank hX hXG hφ

/-- A convex function has a touching affine minorant at the expectation on some convex
subcarrier containing the random vector almost surely. -/
private lemma affine_minorant_touching_expectation_on_carrier
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Set F} {X : Ω → F}
    {φ : F → ℝ} (hX : Integrable X P) (hXG : ∀ᵐ ω ∂P, X ω ∈ G)
    (hφ : ConvexOn ℝ G φ) :
    ∃ K : Set F, K ⊆ G ∧ Convex ℝ K ∧
      (∀ᵐ ω ∂P, X ω ∈ K) ∧
      ∃ a : F →ᵃ[ℝ] ℝ, (∀ x ∈ K, a x ≤ φ x) ∧ a (P[X]) = φ (P[X]) := by
  -- instantiate the rank-bounded induction lemma at the actual affine-span
  -- direction finrank of `G`.
  exact
    affine_minorant_touching_expectation_on_carrier_of_finrank_le
      (d := carrierRank G) (G := G) (X := X) (φ := φ) le_rfl hX hXG hφ

/-- Jensen’s inequality for an integrable random vector `X` in a finite-dimensional real normed
space under a probability measure. If `X` takes values almost surely in `G` and `φ` is convex
on `G`, the negative-part lower integral of `φ ∘ X` is finite and the signed difference
of the positive- and negative-part lower integrals bounds `φ` at the expectation from above. -/
-- Proof sketch: apply the finite-dimensional Jensen argument to `X`; use a touching supporting
-- affine minorant on a convex carrier containing the essential range of `X`, then integrate the
-- affine lower bound.
theorem ereal_le_lintegral_sub_lintegral {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Set F} {X : Ω → F} {φ : F → ℝ} (hX : Integrable X P)
    (hXG : ∀ᵐ ω ∂P, X ω ∈ G) (hφ : ConvexOn ℝ G φ) :
    (∫⁻ ω, ENNReal.ofReal (-φ (X ω)) ∂P) < ⊤ ∧
      (((∫⁻ ω, ENNReal.ofReal (φ (X ω)) ∂P) : EReal) -
          ((∫⁻ ω, ENNReal.ofReal (-φ (X ω)) ∂P) : EReal)) ≥
        (φ (P[X]) : EReal) := by
  obtain ⟨K, _, _, hXK, a, ha_lower, ha_eq⟩ :=
    affine_minorant_touching_expectation_on_carrier hX hXG hφ
  have ha_int : Integrable (fun ω ↦ a (X ω)) P := integrable_affine_comp_of_integrable hX a
  have ha_expect : P[fun ω ↦ a (X ω)] = a (P[X]) := affine_expectation_eq_expectation_apply hX a
  refine ⟨lintegral_neg_comp_lt_top_of_affine_lower_bound hXK ha_lower ha_int, ?_⟩
  exact ereal_jensen_ge_of_affine_lower_bound hXK ha_lower ha_eq ha_int ha_expect

end ConvexOn

namespace ERealFunction

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If a real-valued continuous affine map is a pointwise minorant of `φ` after casting to
`EReal`, then it bounds the real representative of `φ` along any function taking values
in its effective domain almost everywhere. -/
lemma ae_minorant_le_toReal
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (g : ℝ →ᴬ[ℝ] ℝ) {x : Ω → ℝ}
    (hminorant : ∀ y : ℝ, ((g y : ℝ) : EReal) ≤ (φ y : EReal))
    (hφx_mem : ∀ᵐ ω ∂μ, x ω ∈ effectiveDomain φ) :
    ∀ᵐ ω ∂μ, g (x ω) ≤ (φ (x ω) : EReal).toReal := by
  -- On the effective domain, `φ (x ω)` is finite, so the EReal inequality can be converted back
  -- to an inequality in `ℝ`.
  filter_upwards [hφx_mem] with ω hω
  have htop : (φ (x ω) : EReal) ≠ ⊤ := ne_of_lt (mem_effectiveDomain_iff.mp hω)
  have hbot : (φ (x ω) : EReal) ≠ ⊥ := by
    exact ne_of_gt (show (⊥ : EReal) < (φ (x ω) : EReal) from (φ (x ω)).2)
  have hcast : ((g (x ω) : ℝ) : EReal) ≤ (((φ (x ω) : EReal).toReal : ℝ) : EReal) := by
    simpa [EReal.coe_toReal htop hbot] using hminorant (x ω)
  exact EReal.coe_le_coe_iff.mp hcast

/-- Jensen's inequality for a `Γ₀(ℝ)` function over a finite nonzero measure
space. If `x` is integrable, `x` takes values in `effectiveDomain φ` almost everywhere,
`EReal.toReal ∘ φ ∘ x` is integrable, and the average value of `x` lies in
`interior (effectiveDomain φ)`, then the real-valued representative of `φ` at that average is
bounded above by the average of the real-valued representative along `x`. -/
theorem jensen_average_le [IsFiniteMeasure μ] [NeZero μ]
    (φ : ℝ → Set.Ioi (⊥ : EReal)) (hφ : φ ∈ Γ₀(ℝ)) (x : Ω → ℝ) (hx : Integrable x μ)
    (hφx_mem : ∀ᵐ ω ∂μ, x ω ∈ effectiveDomain φ)
    (hφx_toReal : Integrable (fun ω ↦ (φ (x ω) : EReal).toReal) μ)
    (h_average_mem : (⨍ ω, x ω ∂μ) ∈ interior (effectiveDomain φ)) :
    (φ (⨍ ω, x ω ∂μ) : EReal).toReal ≤ ⨍ ω, (φ (x ω) : EReal).toReal ∂μ := by
  -- Take a supporting affine minorant at the average point.
  obtain ⟨g, hg_average, hminorant⟩ :=
    exists_supporting_affine_minorant
      (f := φ) hφ h_average_mem
  -- Compose the supporting affine map with `x` and convert the EReal support inequality to `ℝ`.
  have hgx_int : Integrable (fun ω ↦ g (x ω)) μ :=
    g.integrable_comp_real hx
  have hpointwise :
      ∀ᵐ ω ∂μ, g (x ω) ≤ (φ (x ω) : EReal).toReal :=
    ae_minorant_le_toReal (μ := μ) φ g hminorant hφx_mem
  -- Integrating the pointwise inequality gives the average comparison after rewriting the affine
  -- average.
  have hintegral_le :
      ∫ ω, g (x ω) ∂μ ≤ ∫ ω, (φ (x ω) : EReal).toReal ∂μ :=
    integral_mono_ae hgx_int hφx_toReal hpointwise
  have haverage_le :
      ⨍ ω, g (x ω) ∂μ ≤ ⨍ ω, (φ (x ω) : EReal).toReal ∂μ := by
    rw [MeasureTheory.average_eq, MeasureTheory.average_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hintegral_le (inv_nonneg.mpr ENNReal.toReal_nonneg)
  calc
    (φ (⨍ ω, x ω ∂μ) : EReal).toReal = g (⨍ ω, x ω ∂μ) := by
      simpa using hg_average.symm
    _ = ⨍ ω, g (x ω) ∂μ := by
      simpa using (g.average_comp_real hx).symm
    _ ≤ ⨍ ω, (φ (x ω) : EReal).toReal ∂μ := haverage_le

end ERealFunction
