/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.ODE.Gronwall.Interval
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear differential equations on real intervals

The radius of a time interval for a linear equation may be chosen independently
of the initial vector. This allows local solutions to be continued using
connectedness and uniqueness, without an a priori bound on their values.
-/

public section

open Set Metric Filter
open scoped Topology NNReal

namespace ODE

open ContinuousLinearMap in
/-- Homogenize a linear equation with forcing. The map taking coefficients
`(A, b)` to the augmented operator `(x, r) ↦ (A x + r • b, 0)` is continuous
linear, so any joint regularity of the two coefficients is preserved. -/
@[expose] noncomputable def affineLift (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    ((E →L[𝕜] E) × E) →L[𝕜] ((E × 𝕜) →L[𝕜] E × 𝕜) :=
  let L : ((E →L[𝕜] E) × E) →L[𝕜] ((E × 𝕜) →L[𝕜] E) :=
    ((compL 𝕜 (E × 𝕜) E E).flip (fst 𝕜 E 𝕜)).comp (fst 𝕜 _ _) +
    (smulRightL 𝕜 (E × 𝕜) E (snd 𝕜 E 𝕜)).comp (snd 𝕜 _ _)
  (prodL (𝕜 := 𝕜) (E := E × 𝕜) (F := E) (G := 𝕜) 𝕜).toContinuousLinearMap.comp
    (L.prod 0)

@[simp] theorem affineLift_apply {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (c : (E →L[𝕜] E) × E) (p : E × 𝕜) :
    affineLift 𝕜 E c p = (c.1 p.1 + p.2 • c.2, 0) := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : ℝ → E →L[ℝ] E} {a b c : ℝ} {U : Set ℝ}

/-- Uniqueness on an interval of any endpoint type. Continuity supplies
a norm bound near each coincidence. -/
theorem linear_unique (hU : OrdConnected U) (hc : c ∈ U) (hA : ContinuousOn A U)
    {f g : ℝ → E} (hf : ∀ s ∈ U, HasDerivWithinAt f (A s (f s)) U s)
    (hg : ∀ s ∈ U, HasDerivWithinAt g (A s (g s)) U s) (he : f c = g c) :
    EqOn f g U := by
  apply eqOn_of_local_deriv_bound hU hc hf hg he
  intro x hx _
  refine ⟨‖A x‖ + 1, ?_⟩
  filter_upwards [(hA x hx).norm.eventually (Iio_mem_nhds (lt_add_one _))] with s hs
  rw [← map_sub]
  exact (A s).le_of_opNorm_le (le_of_lt hs) _

variable [CompleteSpace E]

/-- The Picard ball may grow with the initial value. Only the coefficient
bound and the two time spans enter the smallness condition. -/
theorem exists_linear_on_Icc_of_short {M : ℝ} (hc : c ∈ Icc a b)
    (hM : 0 ≤ M) (hshort : M * max (b - c) (c - a) < 1)
    (hA : ContinuousOn A (Icc a b)) (hb : ∀ s ∈ Icc a b, ‖A s‖ ≤ M) (z : E) :
    ∃ f : ℝ → E, f c = z ∧ ∀ s ∈ Icc a b, HasDerivWithinAt f (A s (f s)) (Icc a b) s := by
  let T := max (b - c) (c - a)
  let R := ‖z‖ / (1 - M * T)
  have hpos : 0 < 1 - M * T := sub_pos.mpr hshort
  have hR : 0 ≤ R := div_nonneg (norm_nonneg _) hpos.le
  have he : R * (1 - M * T) = ‖z‖ := div_mul_cancel₀ _ hpos.ne'
  have h : IsPicardLindelof (fun t y => A t y) (⟨c, hc⟩ : Icc a b) (0 : E)
      ⟨R, hR⟩ ‖z‖₊ ⟨M * R, mul_nonneg hM hR⟩ ⟨M, hM⟩ := by
    refine ⟨fun s hs => (show LipschitzWith ⟨M, hM⟩ (A s) from
      (A s).lipschitzWith_of_opNorm_le (hb s hs)).lipschitzOnWith,
      fun y _ => (ContinuousLinearMap.apply ℝ E y).continuous.comp_continuousOn hA, ?_, ?_⟩
    · intro s hs y hy
      exact ((A s).le_of_opNorm_le (hb s hs) y).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hM)
    · change M * R * T ≤ R - ‖z‖
      linarith
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt (mem_closedBall_zero_iff.mpr le_rfl)

/-- Symmetric interval form used for the linearized flow. -/
theorem exists_linear_on_symmetric {T M : ℝ} (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hMT : M * T < 1) (hA : ContinuousOn A (Icc (c - T) (c + T)))
    (hb : ∀ s ∈ Icc (c - T) (c + T), ‖A s‖ ≤ M) (z : E) :
    ∃ f : ℝ → E, f c = z ∧
      ∀ s ∈ Icc (c - T) (c + T), HasDerivWithinAt f (A s (f s)) (Icc (c - T) (c + T)) s :=
  exists_linear_on_Icc_of_short ⟨sub_le_self _ hT, le_add_of_nonneg_right hT⟩ hM
    (by simpa only [add_sub_cancel_left, sub_sub_cancel, max_self] using hMT) hA hb z

/-- All starting times and initial values in one neighborhood admit solutions
on the entire neighborhood. -/
theorem exists_linear_local (hU : IsOpen U) (hA : ContinuousOn A U) (hc : c ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ Ioo (c - ε) (c + ε) ⊆ U ∧
      ∀ t ∈ Ioo (c - ε) (c + ε), ∀ z : E, ∃ f : ℝ → E, f t = z ∧
        ∀ s ∈ Ioo (c - ε) (c + ε), HasDerivAt f (A s (f s)) s := by
  let M := ‖A c‖ + 1
  have hM : 0 < M := by unfold M; positivity
  have hn : ∀ᶠ s in 𝓝 c, s ∈ U ∧ ‖A s‖ < M :=
    (hU.eventually_mem hc).and
      ((hA.continuousAt (hU.mem_nhds hc)).norm.eventually (Iio_mem_nhds (lt_add_one _)))
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp hn
  obtain ⟨ε, hε, he⟩ := exists_between (lt_min hd (show 0 < 1 / (2 * M) by positivity))
  have hseg (s : ℝ) (hs : s ∈ Icc (c - ε) (c + ε)) : s ∈ U ∧ ‖A s‖ < M := by
    apply hball
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, (lt_min_iff.mp he).1]
  have hsub : Icc (c - ε) (c + ε) ⊆ U := fun s hs => (hseg s hs).1
  refine ⟨ε, hε, Ioo_subset_Icc_self.trans hsub, ?_⟩
  intro t ht z
  have hshort : M * max (c + ε - t) (t - (c - ε)) < 1 := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp (lt_min_iff.mp he).2
    have ht' : max (c + ε - t) (t - (c - ε)) ≤ 2 * ε := by
      apply max_le <;> linarith [ht.1, ht.2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht' hM.le) (by linarith)
  obtain ⟨f, hf, hd⟩ := exists_linear_on_Icc_of_short (Ioo_subset_Icc_self ht)
    hM.le hshort (hA.mono hsub) (fun s hs => (hseg s hs).2.le) z
  exact ⟨f, hf, fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)⟩

/-- A continuous linear equation can be continued throughout any open interval,
including an unbounded one. The reachable set is open. A local solution started
near a limit point extends an existing solution across that point, so the
reachable set is also relatively closed. -/
theorem exists_linear_on_open (hU : IsOpen U) (hconn : IsPreconnected U)
    (hA : ContinuousOn A U) (hc : c ∈ U) (z : E) :
    ∃ f : ℝ → E, f c = z ∧ ∀ s ∈ U, HasDerivAt f (A s (f s)) s := by
  classical
  let Sol (V : Set ℝ) (f : ℝ → E) := ∀ s ∈ V, HasDerivAt f (A s (f s)) s
  have agree {V W : Set ℝ} {f g : ℝ → E} {y : ℝ}
      (hv : IsPreconnected V) (hw : IsPreconnected W) (hvu : V ⊆ U)
      (hf : Sol V f) (hg : Sol W g) (hy : y ∈ V ∩ W) (he : f y = g y) :
      EqOn f g (V ∩ W) :=
    linear_unique (hv.ordConnected.inter hw.ordConnected) hy
      (hA.mono (inter_subset_left.trans hvu))
      (fun s hs => (hf s hs.1).hasDerivWithinAt)
      (fun s hs => (hg s hs.2).hasDerivWithinAt) he
  have transfer {f g : ℝ → E} {s : ℝ} (h : HasDerivAt f (A s (f s)) s)
      (he : g =ᶠ[𝓝 s] f) : HasDerivAt g (A s (g s)) s := by
    rw [he.eq_of_nhds]
    exact h.congr_of_eventuallyEq he
  have localSol (t : ℝ) (ht : t ∈ U) : ∃ W : Set ℝ,
      IsOpen W ∧ IsPreconnected W ∧ W ⊆ U ∧ t ∈ W ∧
      ∀ y ∈ W, ∀ v : E, ∃ g, g y = v ∧ Sol W g := by
    obtain ⟨ε, he, hsub, h⟩ := exists_linear_local hU hA ht
    exact ⟨_, isOpen_Ioo, isPreconnected_Ioo, hsub,
      ⟨sub_lt_self _ he, lt_add_of_pos_right _ he⟩, h⟩
  let reach := {t | ∃ V : Set ℝ, IsOpen V ∧ IsPreconnected V ∧ V ⊆ U ∧ c ∈ V ∧
    t ∈ V ∧ ∃ f, f c = z ∧ Sol V f}
  have hopen : IsOpen reach := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨V, ho, hp, hu, hcV, htV, h⟩
    exact mem_of_superset (ho.mem_nhds htV) fun s hs => ⟨V, ho, hp, hu, hcV, hs, h⟩
  have hreach : U ⊆ reach := by
    apply hconn.subset_of_closure_inter_subset hopen
    · obtain ⟨W, ho, hp, hu, hcw, h⟩ := localSol c hc
      exact ⟨c, hc, W, ho, hp, hu, hcw, hcw, h c hcw z⟩
    · rintro t ⟨ht, htU⟩
      obtain ⟨W, hwo, hwp, hwu, htw, hl⟩ := localSol t htU
      obtain ⟨y, hyw, V, hvo, hvp, hvu, hcv, hyv, f, hfc, hf⟩ :=
        mem_closure_iff.mp ht W hwo htw
      obtain ⟨g, hgy, hg⟩ := hl y hyw (f y)
      have hfg := agree hvp hwp hvu hf hg ⟨hyv, hyw⟩ hgy.symm
      let F := V.piecewise f g
      have ev : EqOn F f V := V.piecewise_eqOn f g
      have ew : EqOn F g W := by
        intro s hs
        by_cases hv : s ∈ V
        · exact (ev hv).trans (hfg ⟨hv, hs⟩)
        · exact V.piecewise_eqOn_compl f g hv
      refine ⟨V ∪ W, hvo.union hwo, IsPreconnected.union y hyv hyw hvp hwp,
        union_subset hvu hwu, Or.inl hcv, Or.inr htw, F, (ev hcv).trans hfc, ?_⟩
      rintro s (hs | hs)
      · exact transfer (hf s hs) ((hvo.eventually_mem hs).mono fun _ hx => ev hx)
      · exact transfer (hg s hs) ((hwo.eventually_mem hs).mono fun _ hx => ew hx)
  -- All extensions agree on their overlaps since they agree at c.
  choose! V ho hp hu hcv htv f hfc hf using fun t (ht : t ∈ U) => hreach ht
  refine ⟨fun t => f t t, hfc c hc, fun t ht => transfer (hf t ht t (htv t ht)) ?_⟩
  filter_upwards [(ho t ht).eventually_mem (htv t ht)] with s hs
  have hsu := hu t ht hs
  exact agree (hp s hsu) (hp t ht) (hu s hsu) (hf s hsu) (hf t ht)
    ⟨hcv s hsu, hcv t ht⟩ ((hfc s hsu).trans (hfc t ht).symm) ⟨htv s hsu, hs⟩

end ODE
