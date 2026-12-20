/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.SubtypeDerivative
public import ReasLib.Analysis.Analytic.IteratedSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

import ReasLib.Algebra.Binomial
import ReasLib.Analysis.Analytic.RealPowerSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real analytic functions on subsets of the real line

Real analyticity on a subtype is defined by a convergent scalar power
series on an interval centered at an interior point. On open sets this
agrees with analyticity of the zero extension within the set. A series
representation gives derivatives of every order by termwise differentiation,
and the derivatives at the center determine the coefficients by Taylor's
formula. In particular, the coefficients are unique.

The module also translates a convergent series to a new center inside
its interval of convergence. The binomial coefficient formula gives an
absolutely summable expansion on a smaller interval about the new center.

## References

* Terence Tao, *Analysis II*, Section 4.2.
-/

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

/-- A centered open interval in the real line has no isolated points. -/
private lemma SubtypePowerSeries.hasNoIsolatedPoints_centeredIoo (a r : ℝ) :
    Real.HasNoIsolatedPoints (Set.Ioo (a - r) (a + r)) :=
  (Real.preperfect_iff_hasNoIsolatedPoints _).1 isOpen_Ioo.preperfect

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
      · have hNoIso := SubtypePowerSeries.hasNoIsolatedPoints_centeredIoo a r
        exact ⟨hNoIso, trivial⟩
      · intro x hx
        exact SubtypePowerSeries.seriesFormula_zero f c hc x hx
  | succ k =>
      constructor
      · have hNoIso := SubtypePowerSeries.hasNoIsolatedPoints_centeredIoo a r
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

/-- a pointwise real-analytic witness yields analytic-within-at
for the canonical extension. -/
lemma analyticWithinAt_zeroExtension_of_realAnalyticAt
    {E : Set ℝ} (f : E → ℝ) (a : E)
    (ha : IsRealAnalyticAt E f a) :
    AnalyticWithinAt ℝ (SubtypeExtension E f) E (a : ℝ) := by
  rcases ha with ⟨-, r, hr, hI, c, hsummable, hseries⟩
  let I : Set ℝ := Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)
  let fI : I → ℝ := fun x => f ⟨x, hI x.property⟩
  have hseriesI :
      ∀ x (hx : x ∈ I),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) ∧
          fI ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n := by
    intro x hx
    constructor
    · exact hsummable x hx
    · simpa [fI, I] using hseries x hx
  have hpow :
      HasFPowerSeriesWithinOnBall
        (SubtypeExtension I fI)
        (FormalMultilinearSeries.ofScalars ℝ c)
        I (a : ℝ) (ENNReal.ofReal r) :=
    hasFPowerSeriesWithinOnBall_subtype_of_series hr fI c hseriesI
  have hAnalyticI : AnalyticWithinAt ℝ (SubtypeExtension I fI) I (a : ℝ) :=
    hpow.analyticWithinAt
  have hEqOnI : Set.EqOn (SubtypeExtension E f) (SubtypeExtension I fI) I := by
    intro x hx
    have hxE : x ∈ E := hI (by simpa [I] using hx)
    simp [SubtypeExtension, fI, I, hx, hxE]
  have haI : (a : ℝ) ∈ I := by
    have hleft : (a : ℝ) - r < (a : ℝ) := by linarith
    have hright : (a : ℝ) < (a : ℝ) + r := by linarith
    exact by
      change (a : ℝ) ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)
      exact ⟨hleft, hright⟩
  have hAnalyticI' : AnalyticWithinAt ℝ (SubtypeExtension E f) I (a : ℝ) :=
    hAnalyticI.congr hEqOnI (hEqOnI haI)
  exact hAnalyticI'.congr_set
    (centeredIoo_eventuallyEq_of_subset hr hI)

/-- on open sets, analyticity of the canonical extension implies
the custom pointwise real-analytic property. -/
lemma realAnalyticAt_of_analyticWithinAt_zeroExtension
    {E : Set ℝ} (g : E → ℝ) (hE : IsOpen E) (a : E)
    (ha : AnalyticWithinAt ℝ (SubtypeExtension E g) E (a : ℝ)) :
    IsRealAnalyticAt E g a := by
  have haInterior : (a : ℝ) ∈ interior E := by
    exact mem_interior_iff_mem_nhds.2 (hE.mem_nhds a.property)
  rcases (analyticWithinAt_iff_exists_analyticAt').1 ha with ⟨G, -, hEqOnInsert, hGan⟩
  rcases hGan with ⟨p, hpAt⟩
  rcases hpAt with ⟨R, hR⟩
  have hRpos : 0 < R := hR.r_pos
  rcases (ENNReal.lt_iff_exists_real_btwn).1 hRpos with ⟨ρ, hρnonneg, hρofPos, hρltR⟩
  have hρpos : 0 < ρ := ENNReal.ofReal_pos.1 hρofPos
  rcases (Metric.isOpen_iff.1 hE) (a : ℝ) a.property with ⟨δ, hδpos, hδsub⟩
  let r : ℝ := min ρ δ
  have hrpos : 0 < r := by
    unfold r
    exact lt_min hρpos hδpos
  have hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E := by
    intro x hx
    have hxr : |x - (a : ℝ)| < r := by
      have hleft : -(r) < x - (a : ℝ) := by linarith [hx.1]
      have hright : x - (a : ℝ) < r := by linarith [hx.2]
      exact abs_lt.2 ⟨hleft, hright⟩
    have hrle : r ≤ δ := by
      unfold r
      exact min_le_right _ _
    have hdist : dist x (a : ℝ) < δ := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hxr hrle
    exact hδsub (by simpa [Metric.mem_ball] using hdist)
  let c : ℕ → ℝ := fun n => p.coeff n
  refine ⟨haInterior, r, hrpos, hI, c, ?_, ?_⟩
  · intro x hx
    have hxr : |x - (a : ℝ)| < r := by
      have hleft : -(r) < x - (a : ℝ) := by linarith [hx.1]
      have hright : x - (a : ℝ) < r := by linarith [hx.2]
      exact abs_lt.2 ⟨hleft, hright⟩
    have hrle : r ≤ ρ := by
      unfold r
      exact min_le_left _ _
    have hdistρ : dist x (a : ℝ) < ρ := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hxr hrle
    have hdistR : ENNReal.ofReal (dist x (a : ℝ)) < R := by
      have hdistρ' : ENNReal.ofReal (dist x (a : ℝ)) < ENNReal.ofReal ρ :=
        (ENNReal.ofReal_lt_ofReal_iff hρpos).2 hdistρ
      exact lt_trans hdistρ' hρltR
    have hxBall : x ∈ Metric.eball (a : ℝ) R := by
      change edist x (a : ℝ) < R
      simpa [edist_dist] using hdistR
    have hHasSumG : HasSum (fun n : ℕ => p n (fun _ : Fin n => x - (a : ℝ))) (G x) :=
      hR.hasSum_sub hxBall
    have hTermEq :
        (fun n : ℕ => p n (fun _ : Fin n => x - (a : ℝ))) =
          (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) := by
      funext n
      calc
        p n (fun _ : Fin n => x - (a : ℝ)) = (∏ i : Fin n, (x - (a : ℝ))) * p.coeff n := by
          simpa [smul_eq_mul] using
            (FormalMultilinearSeries.apply_eq_prod_smul_coeff
              (p := p) (y := fun _ : Fin n => x - (a : ℝ)))
        _ = (x - (a : ℝ)) ^ n * p.coeff n := by simp
        _ = c n * (x - (a : ℝ)) ^ n := by
          simp [c, mul_comm, mul_left_comm, mul_assoc]
    have hHasSumTarget :
        HasSum (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) (G x) := by
      rw [← hTermEq]
      exact hHasSumG
    exact hHasSumTarget.summable
  · intro x hx
    have hxinE : x ∈ E := hI hx
    have hEqSubtype : SubtypeExtension E g x = G x := hEqOnInsert (Or.inr hxinE)
    have hEqValue : G x = g ⟨x, hxinE⟩ := by
      calc
        G x = SubtypeExtension E g x := hEqSubtype.symm
        _ = g ⟨x, hxinE⟩ := by simp [SubtypeExtension, hxinE]
    have hxr : |x - (a : ℝ)| < r := by
      have hleft : -(r) < x - (a : ℝ) := by linarith [hx.1]
      have hright : x - (a : ℝ) < r := by linarith [hx.2]
      exact abs_lt.2 ⟨hleft, hright⟩
    have hrle : r ≤ ρ := by
      unfold r
      exact min_le_left _ _
    have hdistρ : dist x (a : ℝ) < ρ := by
      rw [Real.dist_eq]
      exact lt_of_lt_of_le hxr hrle
    have hdistR : ENNReal.ofReal (dist x (a : ℝ)) < R := by
      have hdistρ' : ENNReal.ofReal (dist x (a : ℝ)) < ENNReal.ofReal ρ :=
        (ENNReal.ofReal_lt_ofReal_iff hρpos).2 hdistρ
      exact lt_trans hdistρ' hρltR
    have hxBall : x ∈ Metric.eball (a : ℝ) R := by
      change edist x (a : ℝ) < R
      simpa [edist_dist] using hdistR
    have hHasSumG : HasSum (fun n : ℕ => p n (fun _ : Fin n => x - (a : ℝ))) (G x) :=
      hR.hasSum_sub hxBall
    have hTermEq :
        (fun n : ℕ => p n (fun _ : Fin n => x - (a : ℝ))) =
          (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) := by
      funext n
      calc
        p n (fun _ : Fin n => x - (a : ℝ)) = (∏ i : Fin n, (x - (a : ℝ))) * p.coeff n := by
          simpa [smul_eq_mul] using
            (FormalMultilinearSeries.apply_eq_prod_smul_coeff
              (p := p) (y := fun _ : Fin n => x - (a : ℝ)))
        _ = (x - (a : ℝ)) ^ n * p.coeff n := by simp
        _ = c n * (x - (a : ℝ)) ^ n := by
          simp [c, mul_comm, mul_left_comm, mul_assoc]
    have hHasSumTarget :
        HasSum (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) (G x) := by
      rw [← hTermEq]
      exact hHasSumG
    calc
      g ⟨x, hxinE⟩ = G x := hEqValue.symm
      _ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n := by
        symm
        exact hHasSumTarget.tsum_eq

/-- convert the custom `IsRealAnalyticOn` notion to
mathlib `AnalyticOn` for the canonical extension. -/
lemma helperForTheorem_4_2_1_analyticOnSubtypeExtension_of_IsRealAnalyticOn
    {E : Set ℝ} (f : E → ℝ) (hf : IsRealAnalyticOn E f) :
    AnalyticOn ℝ (SubtypeExtension E f) E := by
  intro x hx
  exact
    analyticWithinAt_zeroExtension_of_realAnalyticAt f ⟨x, hx⟩
      (hf.2 ⟨x, hx⟩)

/-- convert analyticity of the canonical extension
on an open set back to the custom `IsRealAnalyticOn` predicate. -/
lemma helperForTheorem_4_2_1_isRealAnalyticOn_of_analyticOnSubtypeExtension
    {E : Set ℝ} (g : E → ℝ) (hE : IsOpen E)
    (hAnalytic : AnalyticOn ℝ (SubtypeExtension E g) E) :
    IsRealAnalyticOn E g := by
  refine ⟨hE, ?_⟩
  intro a
  exact
    realAnalyticAt_of_analyticWithinAt_zeroExtension g hE a
      (hAnalytic a a.property)

/-- analyticity of an extension propagates to all
iterated subtype derivatives. -/
lemma analyticOn_zeroExtension_iteratedDerivativeSub
    {E : Set ℝ} (f : E → ℝ) (hE : IsOpen E)
    (hAnalytic : AnalyticOn ℝ (SubtypeExtension E f) E) :
    ∀ k : ℕ, AnalyticOn ℝ (SubtypeExtension E (IteratedDerivativeSub E f k)) E := by
  intro k
  have hUnique : UniqueDiffOn ℝ E := by
    simpa using hE.uniqueDiffOn
  have hIterF :
      AnalyticOn ℝ (iteratedFDerivWithin ℝ k (SubtypeExtension E f) E) E :=
    hAnalytic.iteratedFDerivWithin hUnique k
  let evalOnes :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => (1 : ℝ))
  have hScalar :
      AnalyticOn ℝ
        (fun x : ℝ => (iteratedFDerivWithin ℝ k (SubtypeExtension E f) E x) (fun _ => (1 : ℝ)))
        E := by
    simpa [evalOnes, Function.comp] using! ContinuousLinearMap.comp_analyticOn evalOnes hIterF
  have hDerivWithin :
      AnalyticOn ℝ (iteratedDerivWithin k (SubtypeExtension E f) E) E := by
    refine hScalar.congr ?_
    intro x hx
    symm
    exact iteratedDerivWithin_eq_iteratedFDerivWithin
  have hEqOn :
      Set.EqOn
        (SubtypeExtension E (IteratedDerivativeSub E f k))
        (iteratedDerivWithin k (SubtypeExtension E f) E)
        E := by
    intro x hx
    have hxEq :=
      iteratedDerivativeSub_eq_iteratedDerivWithin E f k x hx
    simpa [SubtypeExtension, hx] using hxEq
  exact hDerivWithin.congr hEqOn

/-- real-analytic-on implies once differentiable on the set. -/
lemma isOnceDifferentiableSub_of_realAnalyticOn
    {E : Set ℝ} (g : E → ℝ) (hg : IsRealAnalyticOn E g) :
    IsOnceDifferentiableSub E g := by
  have hAnalytic : AnalyticOn ℝ (SubtypeExtension E g) E :=
    helperForTheorem_4_2_1_analyticOnSubtypeExtension_of_IsRealAnalyticOn g hg
  intro x
  exact hAnalytic.differentiableOn x x.property

/-- if `f : E → ℝ` is real analytic on `E`, then `f` is smooth on `E`.
Moreover, for every integer `k ≥ 0`, the iterated derivative `f^(k)` exists at every
point of `E` and is real analytic on `E`. -/
theorem realAnalyticOn_smooth_iteratedDerivative
    {E : Set ℝ} (f : E → ℝ) (hf : IsRealAnalyticOn E f) :
    IsSmoothSub E f ∧
      ∀ k : ℕ,
        IsOnceDifferentiableSub E (IteratedDerivativeSub E f k) ∧
          IsRealAnalyticOn E (IteratedDerivativeSub E f k) := by
  have hE : IsOpen E := hf.1
  have hNoIso : Real.HasNoIsolatedPoints E :=
    IsOpen.real_hasNoIsolatedPoints hE
  have hAnalytic : AnalyticOn ℝ (SubtypeExtension E f) E :=
    helperForTheorem_4_2_1_analyticOnSubtypeExtension_of_IsRealAnalyticOn f hf
  have hIterAnalytic :
      ∀ k : ℕ, AnalyticOn ℝ (SubtypeExtension E (IteratedDerivativeSub E f k)) E :=
    analyticOn_zeroExtension_iteratedDerivativeSub f hE hAnalytic
  have hIterRealAnalytic :
      ∀ k : ℕ, IsRealAnalyticOn E (IteratedDerivativeSub E f k) := by
    intro k
    exact
      helperForTheorem_4_2_1_isRealAnalyticOn_of_analyticOnSubtypeExtension
        (IteratedDerivativeSub E f k) hE (hIterAnalytic k)
  have hOnceAll :
      ∀ k : ℕ, IsOnceDifferentiableSub E (IteratedDerivativeSub E f k) := by
    intro k
    exact isOnceDifferentiableSub_of_realAnalyticOn
      (IteratedDerivativeSub E f k) (hIterRealAnalytic k)
  have hSmooth : IsSmoothSub E f := by
    intro k
    exact
      isKTimesDifferentiableSub_of_allOnceDifferentiable
        f hNoIso hOnceAll k
  constructor
  · exact hSmooth
  · intro k
    constructor
    · exact hOnceAll k
    · exact hIterRealAnalytic k

/-- the interval center value of the iterated derivative extracts factorial times the coefficient. -/
private lemma SubtypeAnalytic.interval_center_factorial_coeff
    {a r : ℝ} (hr : 0 < r)
    (f : Set.Ioo (a - r) (a + r) → ℝ) (c : ℕ → ℝ)
    (hseries :
      ∀ x (hx : x ∈ Set.Ioo (a - r) (a + r)),
        Summable (fun n : ℕ => c n * (x - a) ^ n) ∧
          f ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - a) ^ n)
    (haI : a ∈ Set.Ioo (a - r) (a + r)) :
    ∀ k : ℕ,
      IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f k ⟨a, haI⟩ =
        (Nat.factorial k : ℝ) * c k := by
  intro k
  rcases
    iteratedDerivWithin_subtype_series hr f c hseries k a haI with
    ⟨-, hSeriesAtCenter⟩
  let term : ℕ → ℝ :=
    fun n => c (n + k) * ((Nat.factorial (n + k) : ℝ) / (Nat.factorial n : ℝ)) * (a - a) ^ n
  have hSub :
      IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f k ⟨a, haI⟩ =
        iteratedDerivWithin
          k
          (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
          (Set.Ioo (a - r) (a + r))
          a := by
    simpa using
      (iteratedDerivativeSub_eq_iteratedDerivWithin
        (Set.Ioo (a - r) (a + r)) f k a haI)
  have hTsumSingle : (∑' n : ℕ, term n) = term 0 := by
    refine tsum_eq_single 0 ?_
    intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    simp [term, hn, hnpos.ne']
  have hTermZero : term 0 = (Nat.factorial k : ℝ) * c k := by
    simp [term, mul_comm, mul_left_comm, mul_assoc]
  calc
    IteratedDerivativeSub (Set.Ioo (a - r) (a + r)) f k ⟨a, haI⟩
        = iteratedDerivWithin
            k
            (SubtypeExtension (Set.Ioo (a - r) (a + r)) f)
            (Set.Ioo (a - r) (a + r))
            a := hSub
    _ = ∑' n : ℕ, term n := by
          simpa [term] using hSeriesAtCenter
    _ = term 0 := hTsumSingle
    _ = (Nat.factorial k : ℝ) * c k := hTermZero

/-- divide the factorial identity to recover coefficients. -/
private lemma SubtypeAnalytic.coeff_of_factorial_identity
    {E : Set ℝ} (f : E → ℝ) (a : E) (c : ℕ → ℝ)
    (hfac : ∀ n : ℕ, IteratedDerivativeSub E f n a = (Nat.factorial n : ℝ) * c n) :
    ∀ n : ℕ, IteratedDerivativeSub E f n a / (Nat.factorial n : ℝ) = c n := by
  intro n
  have hne : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  calc
    IteratedDerivativeSub E f n a / (Nat.factorial n : ℝ)
        = ((Nat.factorial n : ℝ) * c n) / (Nat.factorial n : ℝ) := by rw [hfac n]
    _ = c n := by
          exact mul_div_cancel_left₀ (c n) hne

/-- Taylor's formula: let `E ⊆ ℝ`, let `a : E` be an interior point,
and let `f : E → ℝ` be real analytic at `a`. If for some `r > 0` and coefficients
`c : ℕ → ℝ` one has `f(x) = ∑' n, c n (x-a)^n` for all `x ∈ (a-r, a+r)`, then for
every `k ≥ 0`, `f^(k)(a) = k! * c_k`; in particular,
`f(x) = ∑' n, (f^(n)(a) / n!) (x-a)^n` on `(a-r, a+r)`. -/
theorem iteratedDerivativeSub_taylor
    {E : Set ℝ} (f : E → ℝ) (a : E) (hf : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (c : ℕ → ℝ)
    (hsummable :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hseries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n) :
    (∀ k : ℕ, IteratedDerivativeSub E f k a = (Nat.factorial k : ℝ) * c k) ∧
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ =
          ∑' n : ℕ,
            (IteratedDerivativeSub E f n a / (Nat.factorial n : ℝ)) *
              (x - (a : ℝ)) ^ n := by
  let I : Set ℝ := Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)
  have hI_mem_of_mem_I :
      ∀ {x : ℝ}, x ∈ I → x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) := by
    intro x hx
    simpa [I] using hx
  let fI : I → ℝ := fun x => f ⟨x, hI (hI_mem_of_mem_I x.property)⟩
  have haI : (a : ℝ) ∈ I := by
    have hleft : (a : ℝ) - r < (a : ℝ) := by linarith
    have hright : (a : ℝ) < (a : ℝ) + r := by linarith
    simpa [I] using And.intro hleft hright
  have haIoo : (a : ℝ) ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) := hI_mem_of_mem_I haI
  have hseriesI :
      ∀ x (hx : x ∈ I),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) ∧
          fI ⟨x, hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n := by
    intro x hx
    have hxIoo : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) := hI_mem_of_mem_I hx
    constructor
    · exact hsummable x hxIoo
    · simpa [fI, I, hxIoo] using hseries x hxIoo
  have hIntervalFactorial :
      ∀ k : ℕ,
        IteratedDerivativeSub I fI k ⟨(a : ℝ), haI⟩ = (Nat.factorial k : ℝ) * c k := by
    intro k
    simpa [I, fI] using
      (SubtypeAnalytic.interval_center_factorial_coeff
        (a := (a : ℝ)) (r := r) hr fI c hseriesI haIoo k)
  have hAmbientToInterval :
      ∀ k : ℕ,
        IteratedDerivativeSub E f k a = IteratedDerivativeSub I fI k ⟨(a : ℝ), haI⟩ := by
    intro k
    simpa [I, fI] using
      (iteratedDerivativeSub_eq_centeredIoo_at_center
        (f := f) (a := a) (r := r) hr hI haIoo k)
  have hFactorial :
      ∀ k : ℕ, IteratedDerivativeSub E f k a = (Nat.factorial k : ℝ) * c k := by
    intro k
    calc
      IteratedDerivativeSub E f k a
          = IteratedDerivativeSub I fI k ⟨(a : ℝ), haI⟩ := hAmbientToInterval k
      _ = (Nat.factorial k : ℝ) * c k := hIntervalFactorial k
  have hCoeffRewrite :
      ∀ n : ℕ, IteratedDerivativeSub E f n a / (Nat.factorial n : ℝ) = c n :=
    SubtypeAnalytic.coeff_of_factorial_identity f a c hFactorial
  constructor
  · exact hFactorial
  · intro x hx
    calc
      f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n := hseries x hx
      _ = ∑' n : ℕ,
            (IteratedDerivativeSub E f n a / (Nat.factorial n : ℝ)) *
              (x - (a : ℝ)) ^ n := by
            refine tsum_congr ?_
            intro n
            rw [← hCoeffRewrite n]

/-- from interior membership and two positive radii,
construct a common positive interval radius contained in `E` and bounded by both
given radii. -/
private lemma SubtypeAnalytic.exists_commonIntervalRadius
    {E : Set ℝ} {a : ℝ} (ha : a ∈ interior E)
    {R_c R_d : ℝ} (hR_c : 0 < R_c) (hR_d : 0 < R_d) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R_c ∧ r ≤ R_d ∧ Set.Ioo (a - r) (a + r) ⊆ E := by
  have hnhds : E ∈ nhds a := mem_interior_iff_mem_nhds.1 ha
  rcases Metric.mem_nhds_iff.1 hnhds with ⟨δ, hδpos, hδsub⟩
  refine ⟨min δ (min R_c R_d), ?_, ?_, ?_, ?_⟩
  · exact lt_min hδpos (lt_min hR_c hR_d)
  · exact le_trans (min_le_right δ (min R_c R_d)) (min_le_left R_c R_d)
  · exact le_trans (min_le_right δ (min R_c R_d)) (min_le_right R_c R_d)
  · intro x hx
    have hxAbs : |x - a| < min δ (min R_c R_d) := by
      have hleft : -(min δ (min R_c R_d)) < x - a := by linarith [hx.1]
      have hright : x - a < min δ (min R_c R_d) := by linarith [hx.2]
      exact abs_lt.2 ⟨hleft, hright⟩
    have hxAbsδ : |x - a| < δ := lt_of_lt_of_le hxAbs (min_le_left δ (min R_c R_d))
    have hdist : dist x a < δ := by
      simpa [Real.dist_eq] using hxAbsδ
    have hxBall : x ∈ Metric.ball a δ := by
      simpa [Metric.mem_ball] using hdist
    exact hδsub hxBall

/-- transport power-series data from a radius condition
`|x-a| < R` on `E` to data on a smaller symmetric interval around `a`. -/
private lemma SubtypeAnalytic.seriesData_on_commonInterval
    {E : Set ℝ} {f : E → ℝ} {a r R : ℝ} {u : ℕ → ℝ}
    (hI : Set.Ioo (a - r) (a + r) ⊆ E) (hrR : r ≤ R)
    (hu :
      ∀ x : ℝ, ∀ hxE : x ∈ E, |x - a| < R →
        Summable (fun n : ℕ => u n * (x - a) ^ n) ∧
          f ⟨x, hxE⟩ = ∑' n : ℕ, u n * (x - a) ^ n) :
    ∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (a - r) (a + r),
      Summable (fun n : ℕ => u n * (x - a) ^ n) ∧
        f ⟨x, hI hx⟩ = ∑' n : ℕ, u n * (x - a) ^ n := by
  intro x hx
  have hxAbsR : |x - a| < r := by
    have hleft : -r < x - a := by linarith [hx.1]
    have hright : x - a < r := by linarith [hx.2]
    exact abs_lt.2 ⟨hleft, hright⟩
  exact hu x (hI hx) (lt_of_lt_of_le hxAbsR hrR)

/-- interval power-series data gives real analyticity at
the center. -/
lemma helperForTheorem_4_2_3_isRealAnalyticAt_of_intervalSeriesData
    {E : Set ℝ} (f : E → ℝ) (a : E) (ha : (a : ℝ) ∈ interior E)
    {r : ℝ} (hr : 0 < r)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (u : ℕ → ℝ)
    (hseriesData :
      ∀ x : ℝ, ∀ hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => u n * (x - (a : ℝ)) ^ n) ∧
          f ⟨x, hI hx⟩ = ∑' n : ℕ, u n * (x - (a : ℝ)) ^ n) :
    IsRealAnalyticAt E f a := by
  refine ⟨ha, r, hr, hI, u, ?_, ?_⟩
  · intro x hx
    exact (hseriesData x hx).1
  · intro x hx
    exact (hseriesData x hx).2

/-- cancel a nonzero factorial factor in two identities
for the same iterated derivative sequence. -/
private lemma SubtypeAnalytic.cancel_factorial
    {E : Set ℝ} {f : E → ℝ} {a : E} {c d : ℕ → ℝ}
    (hc : ∀ n : ℕ, IteratedDerivativeSub E f n a = (Nat.factorial n : ℝ) * c n)
    (hd : ∀ n : ℕ, IteratedDerivativeSub E f n a = (Nat.factorial n : ℝ) * d n) :
    ∀ n : ℕ, c n = d n := by
  intro n
  have hEq : (Nat.factorial n : ℝ) * c n = (Nat.factorial n : ℝ) * d n := by
    calc
      (Nat.factorial n : ℝ) * c n = IteratedDerivativeSub E f n a := (hc n).symm
      _ = (Nat.factorial n : ℝ) * d n := hd n
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hfac hEq

/-- Uniqueness of power series: let `E ⊆ ℝ`, let `a` be an interior
point of `E`, and let `f : E → ℝ`. If there are radii `R_c, R_d > 0` and coefficient
sequences `c, d : ℕ → ℝ` such that for every `x ∈ E` with `|x-a| < R_c` one has
`f(x) = ∑' n, c n * (x-a)^n` with convergence, and for every `x ∈ E` with
`|x-a| < R_d` one has `f(x) = ∑' n, d n * (x-a)^n` with convergence, then
`c n = d n` for all `n`. -/
theorem realPowerSeries_coeff_unique
    {E : Set ℝ} (f : E → ℝ) (a : E)
    (ha : (a : ℝ) ∈ interior E)
    (c d : ℕ → ℝ) {R_c R_d : ℝ} (hR_c : 0 < R_c) (hR_d : 0 < R_d)
    (hc :
      ∀ x : ℝ, ∀ hxE : x ∈ E, |x - (a : ℝ)| < R_c →
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) ∧
          f ⟨x, hxE⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    (hd :
      ∀ x : ℝ, ∀ hxE : x ∈ E, |x - (a : ℝ)| < R_d →
        Summable (fun n : ℕ => d n * (x - (a : ℝ)) ^ n) ∧
          f ⟨x, hxE⟩ = ∑' n : ℕ, d n * (x - (a : ℝ)) ^ n) :
    ∀ n : ℕ, c n = d n := by
  rcases
      SubtypeAnalytic.exists_commonIntervalRadius
        (a := (a : ℝ)) ha hR_c hR_d with
    ⟨r, hr, hrRc, hrRd, hI⟩
  have hcI :
      ∀ x : ℝ, ∀ hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) ∧
          f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n :=
    SubtypeAnalytic.seriesData_on_commonInterval
      (a := (a : ℝ)) (u := c) hI hrRc hc
  have hdI :
      ∀ x : ℝ, ∀ hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => d n * (x - (a : ℝ)) ^ n) ∧
          f ⟨x, hI hx⟩ = ∑' n : ℕ, d n * (x - (a : ℝ)) ^ n :=
    SubtypeAnalytic.seriesData_on_commonInterval
      (a := (a : ℝ)) (u := d) hI hrRd hd
  have hfAnalytic : IsRealAnalyticAt E f a :=
    helperForTheorem_4_2_3_isRealAnalyticAt_of_intervalSeriesData
      f a ha hr hI c hcI
  have hTaylorC :
      ∀ k : ℕ, IteratedDerivativeSub E f k a = (Nat.factorial k : ℝ) * c k :=
    (iteratedDerivativeSub_taylor
      f a hfAnalytic hr hI c
      (fun x hx => (hcI x hx).1)
      (fun x hx => (hcI x hx).2)).1
  have hTaylorD :
      ∀ k : ℕ, IteratedDerivativeSub E f k a = (Nat.factorial k : ℝ) * d k :=
    (iteratedDerivativeSub_taylor
      f a hfAnalytic hr hI d
      (fun x hx => (hdI x hx).1)
      (fun x hx => (hdI x hx).2)).1
  exact SubtypeAnalytic.cancel_factorial hTaylorC hTaylorD

namespace ReasLib

open scoped BigOperators

/-- For a real power series centered at `a` and represented on an interval of
radius `r`, suppose the shifted coefficients `d m` are the convergent
factorial-weighted sums at the center `b` of a contained interval of radius
`s`. For every `0 < ε < s`, one constant `C > 0` bounds their absolute
values by `C * (s - ε)⁻¹ ^ m` for all `m : ℕ`. -/
theorem shifted_coefficients_abs_le_of_subradius
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m))
    (ε : ℝ) (hε0 : 0 < ε) (hεs : ε < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, |d m| ≤ C * ((s - ε)⁻¹) ^ m := by
  obtain ⟨C, hC0, hCbound⟩ :=
    tsum_abs_shifted_coeff_le_of_subradius (a : ℝ) hr c hsummable hs hsub ε hε0 hεs
  refine ⟨C, hC0, ?_⟩
  intro m
  let term : ℕ → ℝ := fun n =>
    ((Nat.factorial (n + m) : ℝ) /
          ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
        (b - (a : ℝ)) ^ n * c (n + m)
  have hNormSummable : Summable (fun n : ℕ => ‖term n‖) := by
    simpa only [term, Real.norm_eq_abs] using
      (summable_abs_shifted_coeff_of_Ioo_subset (a : ℝ) hr c hsummable hs hsub m)
  have hTsumAbs : |∑' n : ℕ, term n| ≤ ∑' n : ℕ, |term n| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hNormSummable
  rw [hd m]
  exact hTsumAbs.trans (hCbound m)

/-- For a point in `(b-s, b+s)`, one can choose
`ε` with `0 < ε < s` and still keep a strict gap `|x-b| < s-ε`. -/
private lemma exists_subradius_gap_of_mem_Ioo
    {b s x : ℝ} (hs : 0 < s)
    (hx : x ∈ Set.Ioo (b - s) (b + s)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < s ∧ |x - b| < s - ε := by
  have hxAbs : |x - b| < s := by
    rcases hx with ⟨hxL, hxR⟩
    have hxLeft : -s < x - b := by linarith
    have hxRight : x - b < s := by linarith
    exact abs_lt.2 ⟨hxLeft, hxRight⟩
  refine ⟨(s - |x - b|) / 2, ?_, ?_, ?_⟩
  · linarith
  · linarith [abs_nonneg (x - b)]
  · linarith

/-- The shifted series is absolutely summable at
every point of `(b-s, b+s)`. -/
private lemma summable_abs_shifted_powerSeries_at_point
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)) :
    ∀ x (hx : x ∈ Set.Ioo (b - s) (b + s)),
      Summable (fun m : ℕ => |d m * (x - b) ^ m|) := by
  intro x hx
  obtain ⟨ε, hε0, hεs, hxGap⟩ :=
    exists_subradius_gap_of_mem_Ioo hs hx
  obtain ⟨C, hC0, hCbound⟩ :=
    shifted_coefficients_abs_le_of_subradius
      a f hanalytic hr c hI hsummable hpowerSeries hs hsub d hdSummable hd ε hε0 hεs
  have hsε0 : 0 < s - ε := sub_pos.mpr hεs
  let q : ℝ := |x - b| * (s - ε)⁻¹
  have hqNonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqLtOne : q < 1 := by
    have hDiv : |x - b| / (s - ε) < 1 := (div_lt_one hsε0).2 hxGap
    simpa [q, div_eq_mul_inv] using hDiv
  have hqAbsLtOne : |q| < 1 := by
    simpa [abs_of_nonneg hqNonneg] using hqLtOne
  have hMajorantSummable : Summable (fun m : ℕ => C * q ^ m) := by
    have hGeom : Summable (fun m : ℕ => q ^ m) :=
      summable_geometric_of_abs_lt_one hqAbsLtOne
    exact hGeom.mul_left C
  have hPointwise :
      ∀ m : ℕ, |d m * (x - b) ^ m| ≤ C * q ^ m := by
    intro m
    have hDmBound : |d m| ≤ C * ((s - ε)⁻¹) ^ m := hCbound m
    have hPowNonneg : 0 ≤ |x - b| ^ m := by positivity
    have hMulBound :
        |d m| * |x - b| ^ m ≤ (C * ((s - ε)⁻¹) ^ m) * |x - b| ^ m := by
      exact mul_le_mul_of_nonneg_right hDmBound hPowNonneg
    calc
      |d m * (x - b) ^ m| = |d m| * |(x - b) ^ m| := by rw [abs_mul]
      _ = |d m| * |x - b| ^ m := by rw [abs_pow]
      _ ≤ (C * ((s - ε)⁻¹) ^ m) * |x - b| ^ m := hMulBound
      _ = C * (((s - ε)⁻¹) ^ m * |x - b| ^ m) := by rw [mul_assoc]
      _ = C * (((s - ε)⁻¹ * |x - b|) ^ m) := by rw [← mul_pow]
      _ = C * ((|x - b| * (s - ε)⁻¹) ^ m) := by
          congr 1
          rw [mul_comm]
      _ = C * q ^ m := by rfl
  have hTargetNonneg : ∀ m : ℕ, 0 ≤ |d m * (x - b) ^ m| := by
    intro m
    exact abs_nonneg _
  exact hMajorantSummable.of_nonneg_of_le hTargetNonneg hPointwise

/-- Expand the original power series around `a`
at a point `x ∈ (b-s, b+s)` into a triangular finite sum in powers of
`(x - b)`. -/
private lemma tsum_binomial_expansion_of_interval_series
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (x : ℝ) (hx : x ∈ Set.Ioo (b - s) (b + s)) :
    f ⟨x, hI (hsub hx)⟩ =
      ∑' n : ℕ,
        Finset.sum (Finset.range (n + 1)) (fun m =>
          ((Nat.factorial n : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
              (b - (a : ℝ)) ^ (n - m) * c n * (x - b) ^ m) := by
  have hxSub : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) := hsub hx
  calc
    f ⟨x, hI (hsub hx)⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n := hpowerSeries x hxSub
    _ =
        ∑' n : ℕ,
          c n *
            (Finset.sum (Finset.range (n + 1))
              (fun m =>
                ((Nat.factorial n : ℝ) /
                      ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
                    (b - (a : ℝ)) ^ (n - m) * (x - b) ^ m)) := by
          refine congrArg tsum ?_
          funext n
          rw [ReasLib.sub_pow_eq_sum_factorial_div (a : ℝ) b n x]
    _ =
        ∑' n : ℕ,
          Finset.sum (Finset.range (n + 1)) (fun m =>
            c n *
              (((Nat.factorial n : ℝ) /
                    ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
                  (b - (a : ℝ)) ^ (n - m) * (x - b) ^ m)) := by
          refine congrArg tsum ?_
          funext n
          rw [Finset.mul_sum]
    _ =
        ∑' n : ℕ,
          Finset.sum (Finset.range (n + 1)) (fun m =>
            ((Nat.factorial n : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
                (b - (a : ℝ)) ^ (n - m) * c n * (x - b) ^ m) := by
          refine congrArg tsum ?_
          funext n
          refine Finset.sum_congr rfl ?_
          intro m hm
          ring

/-- Each row sum in the triangular rearrangement
is exactly `d m * (x - b)^m`. -/
private lemma tsum_shifted_coeff_row_mul_pow
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m))
    (x : ℝ) (m : ℕ) :
    (∑' n : ℕ,
        (((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            (b - (a : ℝ)) ^ n * c (n + m)) *
          (x - b) ^ m) =
      d m * (x - b) ^ m := by
  calc
    (∑' n : ℕ,
        (((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            (b - (a : ℝ)) ^ n * c (n + m)) *
          (x - b) ^ m) =
        (∑' n : ℕ,
          ((Nat.factorial (n + m) : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
              (b - (a : ℝ)) ^ n * c (n + m)) *
          (x - b) ^ m := by
          rw [tsum_mul_right]
    _ = d m * (x - b) ^ m := by
          rw [hd m]

/-- If a kernel on `ℕ × ℕ` is summable, then
the triangular range-indexed `tsum` can be rewritten as the corresponding
product-indexed `tsum` via antidiagonal reindexing. -/
private lemma tsum_triangular_eq_tsum_prod
    (K : ℕ → ℕ → ℝ)
    (hK : Summable (fun p : ℕ × ℕ => K p.1 p.2)) :
    (∑' n : ℕ, Finset.sum (Finset.range (n + 1)) (fun m => K m (n - m))) =
      ∑' p : ℕ × ℕ, K p.1 p.2 := by
  let F : (Σ n : ℕ, ↥(Finset.HasAntidiagonal.antidiagonal n)) → ℝ :=
    fun x => K x.2.1.1 x.2.1.2
  have hSigma : Summable F := by
    have hComp :
        Summable ((fun p : ℕ × ℕ => K p.1 p.2) ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) := by
      exact (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff).2 hK
    exact hComp
  have hRows :
      ∀ n : ℕ, Summable (fun ij : ↥(Finset.HasAntidiagonal.antidiagonal n) => K ij.1.1 ij.1.2) := by
    intro n
    exact (hasSum_fintype (fun ij : ↥(Finset.HasAntidiagonal.antidiagonal n) => K ij.1.1 ij.1.2)).summable
  have hOuterSigma :
      (∑' n : ℕ, ∑' ij : ↥(Finset.HasAntidiagonal.antidiagonal n), K ij.1.1 ij.1.2) =
        ∑' x : (Σ n : ℕ, ↥(Finset.HasAntidiagonal.antidiagonal n)), K x.2.1.1 x.2.1.2 := by
    simpa [F] using (hSigma.tsum_sigma' hRows).symm
  have hSigmaProd :
      (∑' x : (Σ n : ℕ, ↥(Finset.HasAntidiagonal.antidiagonal n)), K x.2.1.1 x.2.1.2) =
        ∑' p : ℕ × ℕ, K p.1 p.2 := by
    simpa [F] using
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (fun p : ℕ × ℕ => K p.1 p.2))
  have hInner :
      (fun n : ℕ => ∑' ij : ↥(Finset.HasAntidiagonal.antidiagonal n), K ij.1.1 ij.1.2) =
        fun n : ℕ => Finset.sum (Finset.range (n + 1)) (fun m => K m (n - m)) := by
    funext n
    calc
      ∑' ij : ↥(Finset.HasAntidiagonal.antidiagonal n), K ij.1.1 ij.1.2
          = ∑ ij : ↥(Finset.HasAntidiagonal.antidiagonal n), K ij.1.1 ij.1.2 := by
              rw [tsum_fintype]
      _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, K ij.1 ij.2 := by
            simpa using
              (Finset.sum_finset_coe
                (f := fun ij : ℕ × ℕ => K ij.1 ij.2)
                (s := Finset.HasAntidiagonal.antidiagonal n))
      _ = ∑ m ∈ Finset.range (n + 1), K m (n - m) := by
            simpa using
              (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m k => K m k) n)
  have hInner' :
      (fun n : ℕ => Finset.sum (Finset.range (n + 1)) (fun m => K m (n - m))) =
        fun n : ℕ => ∑' ij : ↥(Finset.HasAntidiagonal.antidiagonal n), K ij.1.1 ij.1.2 := by
    simpa using hInner.symm
  rw [hInner', hOuterSigma, hSigmaProd]

/-- Once a product-indexed kernel is summable,
its `tsum` can be identified with the shifted-coefficient series by evaluating
row `tsum`s. -/
private lemma tsum_prod_eq_shifted_coeff_tsum_of_rows
    (K : ℕ → ℕ → ℝ) (d : ℕ → ℝ) (x b : ℝ)
    (hK : Summable (fun p : ℕ × ℕ => K p.1 p.2))
    (hRows : ∀ m : ℕ, (∑' n : ℕ, K m n) = d m * (x - b) ^ m) :
    (∑' p : ℕ × ℕ, K p.1 p.2) = ∑' m : ℕ, d m * (x - b) ^ m := by
  calc
    (∑' p : ℕ × ℕ, K p.1 p.2) = ∑' m : ℕ, ∑' n : ℕ, K m n := by
      simpa using hK.tsum_prod
    _ = ∑' m : ℕ, d m * (x - b) ^ m := by
      refine congrArg tsum ?_
      funext m
      exact hRows m

/-- For fixed `x ∈ (b-s, b+s)`, the product
kernel
`(m,k) ↦ ((m+k)!/(m!k!)) * (b-a)^k * c (m+k) * (x-b)^m`
is summable on `ℕ × ℕ`. -/
private lemma summable_prod_shifted_kernel_at_point
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (x : ℝ) (hx : x ∈ Set.Ioo (b - s) (b + s)) :
    Summable
      (fun p : ℕ × ℕ =>
        ((Nat.factorial (p.1 + p.2) : ℝ) /
              ((Nat.factorial p.1 : ℝ) * (Nat.factorial p.2 : ℝ))) *
            (b - (a : ℝ)) ^ p.2 * c (p.1 + p.2) * (x - b) ^ p.1) := by
  let K : ℕ → ℕ → ℝ :=
    fun m n =>
      ((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          (b - (a : ℝ)) ^ n * c (n + m) * (x - b) ^ m
  obtain ⟨ε, hε0, hεs, hxGap⟩ :=
    exists_subradius_gap_of_mem_Ioo hs hx
  obtain ⟨C, hC0, hCbound⟩ :=
    tsum_abs_shifted_coeff_le_of_subradius (a : ℝ) hr c hsummable hs hsub ε hε0 hεs
  have hsε0 : 0 < s - ε := sub_pos.mpr hεs
  have hAbsSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            |((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)|) :=
    ReasLib.summable_abs_shifted_coeff_of_Ioo_subset
      (a : ℝ) hr c hsummable hs hsub
  let q : ℝ := |x - b| * (s - ε)⁻¹
  have hqNonneg : 0 ≤ q := by
    dsimp [q]
    positivity
  have hqLtOne : q < 1 := by
    have hDiv : |x - b| / (s - ε) < 1 := (div_lt_one hsε0).2 hxGap
    simpa [q, div_eq_mul_inv] using hDiv
  have hqAbsLtOne : |q| < 1 := by
    simpa [abs_of_nonneg hqNonneg] using hqLtOne
  have hRowSummable : ∀ m : ℕ, Summable (fun n : ℕ => |K m n|) := by
    intro m
    have hScaled :
        Summable
          (fun n : ℕ =>
            |((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)| * |(x - b) ^ m|) := by
      exact (hAbsSummable m).mul_right |(x - b) ^ m|
    have hEq :
        (fun n : ℕ => |K m n|) =
          (fun n : ℕ =>
            |((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)| * |(x - b) ^ m|) := by
      funext n
      dsimp [K]
      rw [abs_mul]
    rw [hEq]
    exact hScaled
  have hRowsBound :
      ∀ m : ℕ, (∑' n : ℕ, |K m n|) ≤ C * q ^ m := by
    intro m
    let term : ℕ → ℝ := fun n =>
      ((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          (b - (a : ℝ)) ^ n * c (n + m)
    have hEqRow :
        (∑' n : ℕ, |K m n|) = (∑' n : ℕ, |term n|) * |x - b| ^ m := by
      have hEqFun : (fun n : ℕ => |K m n|) = fun n : ℕ => |term n| * |x - b| ^ m := by
        funext n
        dsimp [K, term]
        rw [abs_mul, abs_pow]
      rw [hEqFun, tsum_mul_right]
    calc
      (∑' n : ℕ, |K m n|) = (∑' n : ℕ, |term n|) * |x - b| ^ m := hEqRow
      _ ≤ (C * ((s - ε)⁻¹) ^ m) * |x - b| ^ m :=
        mul_le_mul_of_nonneg_right (hCbound m) (pow_nonneg (abs_nonneg _) _)
      _ = C * q ^ m := by
        dsimp only [q]
        rw [mul_pow]
        ac_rfl
  have hMajorantSummable : Summable (fun m : ℕ => C * q ^ m) := by
    have hGeom : Summable (fun m : ℕ => q ^ m) :=
      summable_geometric_of_abs_lt_one hqAbsLtOne
    exact hGeom.mul_left C
  have hRowsTsumSummable : Summable (fun m : ℕ => ∑' n : ℕ, |K m n|) := by
    have hRowTsumNonneg : ∀ m : ℕ, 0 ≤ ∑' n : ℕ, |K m n| := by
      intro m
      exact tsum_nonneg (fun n => abs_nonneg (K m n))
    exact hMajorantSummable.of_nonneg_of_le hRowTsumNonneg hRowsBound
  have hAbsProd : Summable (fun p : ℕ × ℕ => |K p.1 p.2|) := by
    have hNonneg : 0 ≤ fun p : ℕ × ℕ => |K p.1 p.2| := by
      intro p
      exact abs_nonneg (K p.1 p.2)
    exact (summable_prod_of_nonneg hNonneg).2 ⟨hRowSummable, hRowsTsumSummable⟩
  have hProd : Summable (fun p : ℕ × ℕ => K p.1 p.2) := Summable.of_abs hAbsProd
  simpa [K, add_comm, add_left_comm, add_assoc, mul_assoc, mul_left_comm, mul_comm] using hProd

/-- The triangular expansion obtained from the
original series can be reordered into the shifted coefficient series. -/
private lemma tsum_triangular_eq_shifted_powerSeries
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m))
    (x : ℝ) (hx : x ∈ Set.Ioo (b - s) (b + s)) :
    (∑' n : ℕ,
        Finset.sum (Finset.range (n + 1)) (fun m =>
          ((Nat.factorial n : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
              (b - (a : ℝ)) ^ (n - m) * c n * (x - b) ^ m)) =
      ∑' m : ℕ, d m * (x - b) ^ m := by
  let K : ℕ → ℕ → ℝ :=
    fun m k =>
      ((Nat.factorial (m + k) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial k : ℝ))) *
          (b - (a : ℝ)) ^ k * c (m + k) * (x - b) ^ m
  have hRangeToK :
      (fun n : ℕ =>
        Finset.sum (Finset.range (n + 1)) (fun m =>
          ((Nat.factorial n : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
              (b - (a : ℝ)) ^ (n - m) * c n * (x - b) ^ m)) =
      (fun n : ℕ => Finset.sum (Finset.range (n + 1)) (fun m => K m (n - m))) := by
    funext n
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hmle : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hmn : m + (n - m) = n := Nat.add_sub_of_le hmle
    simp [K, hmn, mul_assoc, mul_left_comm, mul_comm]
  have hRows : ∀ m : ℕ, (∑' n : ℕ, K m n) = d m * (x - b) ^ m := by
    intro m
    simpa [K, mul_assoc, mul_left_comm, mul_comm, add_comm, add_left_comm, add_assoc] using
      (tsum_shifted_coeff_row_mul_pow
        a f hanalytic hr c hI hsummable hpowerSeries hs hsub d hdSummable hd x m)
  have hK : Summable (fun p : ℕ × ℕ => K p.1 p.2) := by
    simpa [K, add_comm, add_left_comm, add_assoc, mul_assoc, mul_left_comm, mul_comm] using
      (summable_prod_shifted_kernel_at_point
        a f hanalytic hr c hI hsummable hpowerSeries hs hsub x hx)
  calc
    (∑' n : ℕ,
        Finset.sum (Finset.range (n + 1)) (fun m =>
          ((Nat.factorial n : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
              (b - (a : ℝ)) ^ (n - m) * c n * (x - b) ^ m))
        = ∑' n : ℕ, Finset.sum (Finset.range (n + 1)) (fun m => K m (n - m)) := by
          refine congrArg tsum ?_
          exact hRangeToK
    _ = ∑' p : ℕ × ℕ, K p.1 p.2 :=
      tsum_triangular_eq_tsum_prod K hK
    _ = ∑' m : ℕ, d m * (x - b) ^ m :=
      tsum_prod_eq_shifted_coeff_tsum_of_rows K d x b hK hRows

/-- A convergent real power series representing a subtype function on a centered
open interval can be recentered at `b` on a contained open interval of radius
`s`. With the convergent factorial-weighted sums as coefficients `d`, the
shifted series converges absolutely and equals the function at every point of
the smaller interval. -/
theorem shifted_powerSeries_absSummable_and_eq_on_Ioo
    {E : Set ℝ} (a : E) (f : E → ℝ)
    (hanalytic : IsRealAnalyticAt E f a)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n)
    {b s : ℝ} (hs : 0 < s)
    (hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r))
    (d : ℕ → ℝ)
    (hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)))
    (hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)) :
    ∀ x (hx : x ∈ Set.Ioo (b - s) (b + s)),
      Summable (fun m : ℕ => |d m * (x - b) ^ m|) ∧
        f ⟨x, hI (hsub hx)⟩ =
          ∑' m : ℕ, d m * (x - b) ^ m := by
  intro x hx
  refine ⟨?_, ?_⟩
  · exact
      summable_abs_shifted_powerSeries_at_point
        a f hanalytic hr c hI hsummable hpowerSeries hs hsub d hdSummable hd x hx
  ·
    calc
      f ⟨x, hI (hsub hx)⟩ =
          ∑' n : ℕ,
            Finset.sum (Finset.range (n + 1)) (fun m =>
              ((Nat.factorial n : ℝ) /
                    ((Nat.factorial m : ℝ) * (Nat.factorial (n - m) : ℝ))) *
                  (b - (a : ℝ)) ^ (n - m) * c n * (x - b) ^ m) :=
        tsum_binomial_expansion_of_interval_series
          a f hanalytic hr c hI hsummable hpowerSeries hs hsub x hx
      _ = ∑' m : ℕ, d m * (x - b) ^ m :=
        tsum_triangular_eq_shifted_powerSeries
          a f hanalytic hr c hI hsummable hpowerSeries hs hsub d hdSummable hd x hx

/-- If a real-valued subtype function is represented by a convergent real power
series on a centered open interval of positive radius contained in its domain,
it is real analytic at every point of that interval. -/
theorem isRealAnalyticAt_of_mem_powerSeries_Ioo
    {E : Set ℝ} (a : E) (f : E → ℝ)
    {r : ℝ} (hr : 0 < r) (c : ℕ → ℝ)
    (hI : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ⊆ E)
    (hsummable :
      ∀ x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n))
    (hpowerSeries :
      ∀ x (hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
        f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n) :
    ∀ b (hb : b ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r)),
      IsRealAnalyticAt E f ⟨b, hI hb⟩ := by
  have hseriesAtA :
      ∀ x : ℝ, ∀ hx : x ∈ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r),
        Summable (fun n : ℕ => c n * (x - (a : ℝ)) ^ n) ∧
          f ⟨x, hI hx⟩ = ∑' n : ℕ, c n * (x - (a : ℝ)) ^ n := by
    intro x hx
    exact ⟨hsummable x hx, hpowerSeries x hx⟩
  have hLeftA : (a : ℝ) - r < (a : ℝ) := by
    linarith [hr]
  have hRightA : (a : ℝ) < (a : ℝ) + r := by
    linarith [hr]
  have hIooNhdsA : Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) ∈ nhds (a : ℝ) :=
    Ioo_mem_nhds hLeftA hRightA
  have hEnhdsA : E ∈ nhds (a : ℝ) :=
    Filter.mem_of_superset hIooNhdsA hI
  have haInterior : (a : ℝ) ∈ interior E :=
    mem_interior_iff_mem_nhds.2 hEnhdsA
  have hanalytic : IsRealAnalyticAt E f a :=
    helperForTheorem_4_2_3_isRealAnalyticAt_of_intervalSeriesData
      f a haInterior hr hI c hseriesAtA
  intro b hb
  let s : ℝ := min (b - ((a : ℝ) - r)) (((a : ℝ) + r) - b)
  have hs : 0 < s := by
    have hbLeft : (a : ℝ) - r < b := hb.1
    have hbRight : b < (a : ℝ) + r := hb.2
    dsimp [s]
    exact lt_min (by linarith) (by linarith)
  have hsub : Set.Ioo (b - s) (b + s) ⊆ Set.Ioo ((a : ℝ) - r) ((a : ℝ) + r) := by
    intro x hx
    have hsLeft : s ≤ b - ((a : ℝ) - r) := by
      dsimp [s]
      exact min_le_left _ _
    have hsRight : s ≤ ((a : ℝ) + r) - b := by
      dsimp [s]
      exact min_le_right _ _
    have hLower : (a : ℝ) - r ≤ b - s := by
      linarith [hsLeft]
    have hUpper : b + s ≤ (a : ℝ) + r := by
      linarith [hsRight]
    refine Set.mem_Ioo.mpr ?_
    constructor
    · exact lt_of_le_of_lt hLower hx.1
    · exact lt_of_lt_of_le hx.2 hUpper
  let hIb : Set.Ioo (b - s) (b + s) ⊆ E := fun x hx => hI (hsub hx)
  have hLeftB : b - s < b := by
    linarith [hs]
  have hRightB : b < b + s := by
    linarith [hs]
  have hIooNhdsB : Set.Ioo (b - s) (b + s) ∈ nhds b :=
    Ioo_mem_nhds hLeftB hRightB
  have hEnhdsB : E ∈ nhds b :=
    Filter.mem_of_superset hIooNhdsB hIb
  have hbInterior : b ∈ interior E :=
    mem_interior_iff_mem_nhds.2 hEnhdsB
  let d : ℕ → ℝ :=
    fun m =>
      ∑' n : ℕ,
        ((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            (b - (a : ℝ)) ^ n * c (n + m)
  have hdSummable :
      ∀ m : ℕ,
        Summable
          (fun n : ℕ =>
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m)) := by
    intro m
    let term : ℕ → ℝ :=
      fun n =>
        ((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            (b - (a : ℝ)) ^ n * c (n + m)
    have hAbs :
        Summable (fun n : ℕ => |term n|) := by
      simpa [term] using
        (ReasLib.summable_abs_shifted_coeff_of_Ioo_subset
          (a : ℝ) hr c hsummable hs hsub m)
    have hNorm : Summable (fun n : ℕ => ‖term n‖) := by
      simpa [Real.norm_eq_abs] using hAbs
    have hTermSummable : Summable term := Summable.of_norm hNorm
    simpa [term] using hTermSummable
  have hd :
      ∀ m : ℕ,
        d m =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                  ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
                (b - (a : ℝ)) ^ n * c (n + m) := by
    intro m
    rfl
  have hShifted :
      ∀ x (hx : x ∈ Set.Ioo (b - s) (b + s)),
        Summable (fun m : ℕ => |d m * (x - b) ^ m|) ∧
          f ⟨x, hI (hsub hx)⟩ = ∑' m : ℕ, d m * (x - b) ^ m :=
    shifted_powerSeries_absSummable_and_eq_on_Ioo
      a f hanalytic hr c hI hsummable hpowerSeries hs hsub d hdSummable hd
  have hseriesAtB :
      ∀ x : ℝ, ∀ hx : x ∈ Set.Ioo (b - s) (b + s),
        Summable (fun m : ℕ => d m * (x - b) ^ m) ∧
          f ⟨x, hIb hx⟩ = ∑' m : ℕ, d m * (x - b) ^ m := by
    intro x hx
    have hShiftedAtx := hShifted x hx
    have hNorm : Summable (fun m : ℕ => ‖d m * (x - b) ^ m‖) := by
      simpa [Real.norm_eq_abs] using hShiftedAtx.1
    have hSummable : Summable (fun m : ℕ => d m * (x - b) ^ m) :=
      summable_norm_iff.mp hNorm
    refine ⟨hSummable, ?_⟩
    simpa [hIb] using hShiftedAtx.2
  exact
    helperForTheorem_4_2_3_isRealAnalyticAt_of_intervalSeriesData
      f ⟨b, hI hb⟩ hbInterior hs hIb d hseriesAtB

end ReasLib
