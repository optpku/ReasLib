module

public import ReasLib.Analysis.Calculus.SubtypeDerivative
public import ReasLib.Analysis.Analytic.IteratedSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Classical

/-- A real-valued function on a set subtype is real analytic at a point when the point is interior and the function is represented by a convergent scalar power series on a contained centered interval of positive radius. -/
def IsRealAnalyticAt (E : Set ℝ) (f : E → ℝ) (a : E) : Prop :=
  (a : ℝ) ∈ interior E ∧
    ∃ r : ℝ, 0 < r ∧
        ∃ hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E,
        ∃ c : ℕ → ℝ,
          (∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
            Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n)) ∧
          ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
            f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n

/-- A real-valued function on a set subtype is real analytic on the set when the set is open and the function is real analytic at every subtype point. -/
def IsRealAnalyticOn (E : Set ℝ) (f : E → ℝ) : Prop :=
  IsOpen E ∧ ∀ a : E, IsRealAnalyticAt E f a

/-- At order zero, the factorial coefficient ratio leaves each power-series term unchanged. -/
private lemma SubtypePowerSeries.seriesTerm_zero
    (c : ℕ → ℝ) (a x : ℝ) :
    (fun n : ℕ =>
      c (n + 0) *
        ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
          (x - a) ^ n) =
      (fun n : ℕ => c n * (x - a) ^ n) := by
  funext n
  have hne : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  calc
    c (n + 0) *
          ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
            (x - a) ^ n
        = c n * ((Nat.factorial n : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n := by
            simp
    _ = c n * 1 * (x - a) ^ n := by rw [div_self hne]
    _ = c n * (x - a) ^ n := by simp

/-- A convergent scalar power-series representation is also the series formula for the zeroth subtype derivative. -/
private lemma SubtypePowerSeries.seriesFormula_zero
    {a r : ℝ} (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
      Summable
          (fun n : ℕ =>
            c (n + 0) *
              ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
                (x - a) ^ n) ∧
        IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f 0 ⟨x, hx⟩ =
          ∑' n : ℕ,
            c (n + 0) *
              ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
                (x - a) ^ n := by
  intro x hx
  rcases hc x hx with ⟨hsum, hEq⟩
  have hterm :
      (fun n : ℕ =>
        c (n + 0) *
          ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
            (x - a) ^ n) =
        (fun n : ℕ => c n * (x - a) ^ n) :=
    SubtypePowerSeries.seriesTerm_zero c a x
  have hterm_pointwise :
      ∀ n : ℕ,
        c (n + 0) *
            ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
              (x - a) ^ n =
          c n * (x - a) ^ n := by
    intro n
    exact congrFun hterm n
  have hterm_pointwise_symm :
      ∀ n : ℕ,
        c n * (x - a) ^ n =
          c (n + 0) *
            ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
              (x - a) ^ n := by
    intro n
    exact (hterm_pointwise n).symm
  constructor
  · exact hsum.congr hterm_pointwise_symm
  · calc
      IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f 0 ⟨x, hx⟩
          = ∑' n : ℕ, c n * (x - a) ^ n := by
              simpa [IteratedDerivativeSub] using hEq
      _ = ∑' n : ℕ,
            c (n + 0) *
              ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
                (x - a) ^ n := by
            have htsum :
                (∑' n : ℕ,
                  c (n + 0) *
                    ((Nat.factorial (n + 0) : ℝ) / (Nat.factorial n : ℝ)) *
                      (x - a) ^ n) =
                  (∑' n : ℕ, c n * (x - a) ^ n) := by
              exact tsum_congr hterm_pointwise
            exact htsum.symm

/-- A scalar power-series representation on a centered real interval of positive radius gives the zero extension a formal power-series certificate within that interval. -/
lemma hasFPowerSeriesWithinOnBall_subtype_of_series
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    HasFPowerSeriesWithinOnBall
      (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
      (FormalMultilinearSeries.ofScalars ℝ c)
      (Set.Ioo (a - r) (a + r)) a (ENNReal.ofReal r) := by
  refine HasFPowerSeriesWithinOnBall.mk ?_ (ENNReal.ofReal_pos.2 hr) ?_
  · refine ENNReal.le_of_forall_nnreal_lt ?_
    intro q hq
    have hq_real : (q : ℝ) < r := by
      have hq_top : (q : ENNReal) ≠ ⊤ := by simp
      exact (ENNReal.lt_ofReal_iff_toReal_lt hq_top).1 hq
    have hq_nonneg : 0 ≤ (q : ℝ) := by exact q.2
    have hqx : a + (q : ℝ) ∈ Set.Ioo (a - r) (a + r) := by
      constructor
      · linarith
      · linarith
    rcases hc (a + (q : ℝ)) hqx with ⟨hsum_q, hEq_q⟩
    have hsummable_q : Summable (fun n : ℕ => c n * (q : ℝ) ^ n) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsum_q
    have hsummable_norm_q : Summable (fun n : ℕ => ‖c n‖ * (q : ℝ) ^ n) := by
      refine (hsummable_q.norm).congr ?_
      intro n
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hq_nonneg n)]
    have hsummable_norm_series :
        Summable (fun n : ℕ => ‖(FormalMultilinearSeries.ofScalars ℝ c n)‖ * (q : ℝ) ^ n) := by
      refine hsummable_norm_q.congr ?_
      intro n
      simp
    exact FormalMultilinearSeries.le_radius_of_summable_norm
      (FormalMultilinearSeries.ofScalars ℝ c) hsummable_norm_series
  · intro y hy_mem hy_ball
    have hy_abs : |y| < r := by
      rw [Metric.mem_eball, edist_dist] at hy_ball
      have hy_dist : dist y 0 < r := (ENNReal.ofReal_lt_ofReal_iff hr).1 hy_ball
      simpa [Real.dist_eq] using hy_dist
    have hy_lt : -r < y ∧ y < r := by
      exact abs_lt.1 hy_abs
    have hxy : a + y ∈ Set.Ioo (a - r) (a + r) := by
      constructor <;> linarith
    rcases hc (a + y) hxy with ⟨hsummable_xy, hEq_xy⟩
    have hSubtype :
        SubtypeExtension (Set.Ioo (a - r) (a + r)) f (a + y) = f ⟨a + y, hxy⟩ := by
      simp [SubtypeExtension, hxy]
    have hHasSum_xy :
        HasSum (fun n : ℕ => c n * ((a + y) - a) ^ n)
          (SubtypeExtension (Set.Ioo (a - r) (a + r)) f (a + y)) := by
      rw [hSubtype, hEq_xy]
      exact hsummable_xy.hasSum
    have hHasSum_y :
        HasSum (fun n : ℕ => c n * y ^ n)
          (SubtypeExtension (Set.Ioo (a - r) (a + r)) f (a + y)) := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hHasSum_xy
    exact hHasSum_y.congr (by
      intro n
      simp [smul_eq_mul, mul_comm])

/-- On a centered interval of positive radius, the iterated within-set derivatives of a scalar power-series representation are represented by the summable termwise differentiated series. -/
lemma iteratedDerivWithin_subtype_series
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ k x (hx : x ∈ Set.Ioo (a - r) (a + r)),
      Summable
          (fun n : ℕ =>
            c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n) ∧
        iteratedDerivWithin k (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
          (Set.Ioo (a - r) (a + r)) x =
          ∑' n : ℕ,
            c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n := by
  intro k x hx
  let E : Set ℝ := Set.Ioo (a - r) (a + r)
  let g : ℝ → ℝ := SubtypeExtension E f
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ c
  let hpow : HasFPowerSeriesWithinOnBall g p E a (ENNReal.ofReal r) :=
    hasFPowerSeriesWithinOnBall_subtype_of_series hr f c hc
  have hSubsetBall : E ⊆ Metric.eball a (ENNReal.ofReal r) := by
    intro y hy
    rcases hy with ⟨hy_left, hy_right⟩
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, abs_sub_comm, ENNReal.ofReal_lt_ofReal_iff hr]
    exact abs_lt.2 (by constructor <;> linarith)
  have ha_mem : a ∈ E := by
    change a ∈ Set.Ioo (a - r) (a + r)
    constructor <;> linarith
  have hAnalyticAux : AnalyticOn ℝ g (insert a E ∩ Metric.eball a (ENNReal.ofReal r)) :=
    hpow.analyticOn
  have hAnalytic : AnalyticOn ℝ g E := by
    refine hAnalyticAux.mono ?_
    intro y hy
    exact ⟨Or.inr hy, hSubsetBall hy⟩
  have hUnique : UniqueDiffOn ℝ E := by
    simpa [E] using uniqueDiffOn_Ioo (a - r) (a + r)
  have hpowk : HasFPowerSeriesWithinOnBall (iteratedFDerivWithin ℝ k g E)
      (p.iteratedFDerivSeries k) E a (ENNReal.ofReal r) :=
    hpow.iteratedFDerivWithin hAnalytic k hUnique ha_mem
  have hxBall : x ∈ Metric.eball a (ENNReal.ofReal r) := by
    rcases hx with ⟨hxL, hxR⟩
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff hr]
    exact abs_lt.2 (by constructor <;> linarith)
  have hHasSumMultilin :
      HasSum (fun n : ℕ => p.iteratedFDerivSeries k n (fun _ : Fin n => x - a))
        (iteratedFDerivWithin ℝ k g E x) := by
    have hy : x ∈ (insert a E) ∩ Metric.eball a (ENNReal.ofReal r) :=
      ⟨Or.inr (by simpa [E] using hx), hxBall⟩
    simpa [E] using hpowk.hasSum_sub (y := x) hy
  let evalOnes : (ℝ [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ : Fin k => (1 : ℝ))
  have hHasSumScalar :
      HasSum
        (fun n : ℕ =>
          (p.iteratedFDerivSeries k n (fun _ : Fin n => x - a)) (fun _ : Fin k => (1 : ℝ)))
        ((iteratedFDerivWithin ℝ k g E x) (fun _ : Fin k => (1 : ℝ))) := by
    simpa [evalOnes, Function.comp] using!
      hHasSumMultilin.map evalOnes evalOnes.continuous
  have hTerm :
      (fun n : ℕ =>
        (p.iteratedFDerivSeries k n (fun _ : Fin n => x - a)) (fun _ : Fin k => (1 : ℝ))) =
      (fun n : ℕ =>
        c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n) := by
    funext n
    simpa [p] using FormalMultilinearSeries.iteratedFDerivSeries_ofScalars_apply c k n (x - a)
  have hHasSumTarget :
      HasSum
        (fun n : ℕ =>
          c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n)
        ((iteratedFDerivWithin ℝ k g E x) (fun _ : Fin k => (1 : ℝ))) := by
    rw [← hTerm]
    exact hHasSumScalar
  constructor
  · exact hHasSumTarget.summable
  · calc
      iteratedDerivWithin k g E x = (iteratedFDerivWithin ℝ k g E x) (fun _ : Fin k => (1 : ℝ)) := by
        symm
        exact iteratedDerivWithin_eq_iteratedFDerivWithin
      _ = ∑' n : ℕ,
            c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (x - a) ^ n := by
          exact hHasSumTarget.tsum_eq.symm

/-- A scalar power-series representation on a centered interval of positive radius makes every recursive subtype derivative once differentiable. -/
lemma isOnceDifferentiableSub_iteratedDerivativeSub_of_series
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hc :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∀ n : ℕ,
      IsOnceDifferentiableSub (Set.Ioo (a - r) (a + r))
        (IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f n) := by
  let E : Set ℝ := Set.Ioo (a - r) (a + r)
  let hpow : HasFPowerSeriesWithinOnBall
      (SubtypeExtension E f)
      (FormalMultilinearSeries.ofScalars ℝ c)
      E a (ENNReal.ofReal r) :=
    hasFPowerSeriesWithinOnBall_subtype_of_series hr f c hc
  have ha_mem : a ∈ E := by
    change a ∈ Set.Ioo (a - r) (a + r)
    constructor <;> linarith
  have hSubsetBall : E ⊆ Metric.eball a (ENNReal.ofReal r) := by
    intro x hx
    rcases hx with ⟨hx_left, hx_right⟩
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, abs_sub_comm, ENNReal.ofReal_lt_ofReal_iff hr]
    exact abs_lt.2 (by constructor <;> linarith)
  have hAnalyticAux : AnalyticOn ℝ (SubtypeExtension E f) (insert a E ∩ Metric.eball a (ENNReal.ofReal r)) :=
    hpow.analyticOn
  have hAnalytic : AnalyticOn ℝ (SubtypeExtension E f) E := by
    refine hAnalyticAux.mono ?_
    intro x hx
    exact ⟨Or.inr hx, hSubsetBall hx⟩
  have hUnique : UniqueDiffOn ℝ E := by
    simpa [E] using uniqueDiffOn_Ioo (a - r) (a + r)
  have hContDiff : ContDiffOn ℝ ⊤ (SubtypeExtension E f) E :=
    hAnalytic.contDiffOn hUnique
  simpa [E] using
    isOnceDifferentiableSub_iteratedDerivativeSub_of_contDiffOn f hContDiff hUnique

/-- A function represented by a convergent scalar power series on a centered interval of positive radius is differentiable to every finite order, and one coefficient sequence represents both the function and all its recursive subtype derivatives by summable factorial-weighted series. -/
theorem realAnalyticOnInterval_iteratedDerivative_eq_powerSeries
    {a r : ℝ} (hr : 0 < r) (f : Set.Ioo (a - r) (a + r) → ℝ)
    (hseries :
      ∃ c : ℕ → ℝ,
        ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
          Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
            f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) :
    ∃ c : ℕ → ℝ,
      (∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n) ∧
      ∀ k : ℕ,
        IsKTimesDifferentiableSub (Set.Ioo (a - r) (a + r)) f k ∧
          ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
            Summable
              (fun n : ℕ =>
                c (n + k) *
                  ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
                    (x - a) ^ n) ∧
              IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f k ⟨x, hx⟩ =
                ∑' n : ℕ,
                  c (n + k) *
                    ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) *
                      (x - a) ^ n := by
  rcases hseries with ⟨c, hc⟩
  refine ⟨c, hc, ?_⟩
  intro k
  cases k with
  | zero =>
      constructor
      · have hNoIso : ∀ x ∈ Set.Ioo (a - r) (a + r), x ∈ closure (Set.Ioo (a - r) (a + r) \ {x}) :=
          fun x hx => mem_closure_iff_clusterPt.2
            (accPt_principal_iff_clusterPt.1 (isOpen_Ioo.preperfect x hx))
        exact ⟨hNoIso, trivial⟩
      · intro x hx
        exact SubtypePowerSeries.seriesFormula_zero f c hc x hx
  | succ k =>
      constructor
      · have hNoIso : ∀ x ∈ Set.Ioo (a - r) (a + r), x ∈ closure (Set.Ioo (a - r) (a + r) \ {x}) :=
          fun x hx => mem_closure_iff_clusterPt.2
            (accPt_principal_iff_clusterPt.1 (isOpen_Ioo.preperfect x hx))
        have hOnceAll :
            ∀ n : ℕ,
              IsOnceDifferentiableSub (Set.Ioo (a - r) (a + r))
                (IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f n) :=
          isOnceDifferentiableSub_iteratedDerivativeSub_of_series hr f c hc
        exact
          isKTimesDifferentiableSub_of_allOnceDifferentiable
            f hNoIso hOnceAll (Nat.succ k)
      · intro x hx
        rcases
          iteratedDerivWithin_subtype_series hr f c hc (Nat.succ k) x hx with
          ⟨hsum, hSeriesWithin⟩
        refine ⟨hsum, ?_⟩
        calc
          IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f (Nat.succ k) ⟨x, hx⟩
              = iteratedDerivWithin (Nat.succ k)
                  (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
                  (Set.Ioo (a - r) (a + r)) x := by
                  exact
                    iteratedDerivativeSub_eq_iteratedDerivWithin
                      (Set.Ioo (a - r) (a + r)) f (Nat.succ k) x hx
          _ = ∑' n : ℕ,
                c (n + Nat.succ k) *
                  ((Nat.factorial (n + Nat.succ k) : ℝ) / (Nat.factorial n : ℝ)) *
                    (x - a) ^ n := hSeriesWithin
