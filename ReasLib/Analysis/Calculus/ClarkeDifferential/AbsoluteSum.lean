/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative.ContDiff
import ReasLib.Analysis.Calculus.ContDiff.Lipschitz
import ReasLib.Analysis.LocallyConvex.WeakDualSeparation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Clarke differential of a finite sum of absolute values

For a finite family of continuously differentiable real-valued functions on
a real Hilbert space, the Clarke differential of the sum of their absolute
values consists of weighted sums of the gradients, viewed as dual
functionals. The weight is the sign of the function value at the base point
when that value is nonzero and ranges over `[-1, 1]` when it is zero.
The Clarke directional derivative is the sum of the corresponding signed
or absolute directional evaluations.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 14.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace
open scoped BigOperators ClarkeDirectionalDerivative ClarkeDifferential

section

variable {E : Type*}

/-- Coefficient families on the subtype of a finite set for the Clarke differential of the
sum of absolute branch values. The coefficient of each nonzero branch value is its sign,
and a zero branch value permits any coefficient in the closed interval from −1 to 1. -/
def absoluteSumCoefficients {ι : Type*} (s : Finset ι) (c : ι → E → ℝ) (x : E) :
    Set (↑s → ℝ) :=
  {μ |
    (∀ i : ↑s, 0 < c i x → μ i = 1) ∧
    (∀ i : ↑s, c i x < 0 → μ i = -1) ∧
    ∀ i : ↑s, c i x = 0 → μ i ∈ Set.Icc (-1 : ℝ) 1}

/-- Admissibility fixes the coefficient to the sign of each nonzero branch value
and permits any coefficient in the closed interval from −1 to 1 at each zero branch value. -/
theorem mem_absoluteSumCoefficients_iff {ι : Type*} {s : Finset ι} {c : ι → E → ℝ}
    {x : E} {μ : ↑s → ℝ} :
    μ ∈ absoluteSumCoefficients s c x ↔
      (∀ i : ↑s, 0 < c i x → μ i = 1) ∧
      (∀ i : ↑s, c i x < 0 → μ i = -1) ∧
      ∀ i : ↑s, c i x = 0 → μ i ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- The admissible coefficient box is nonempty; choose the
canonical sign coefficient `1`, `-1`, or `0` according to the sign of `c_i(x)`. -/
theorem absoluteSumCoefficients_nonempty {ι : Type*} (s : Finset ι) (c : ι → E → ℝ) (x : E) :
    (absoluteSumCoefficients s c x).Nonempty := by
  classical
  let μ : ↑s → ℝ := fun i ↦
    if 0 < c i x then 1 else if c i x < 0 then -1 else 0
  refine ⟨μ, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i hi_pos
    simp [μ, hi_pos, not_lt.mpr hi_pos.le]
  · intro i hi_neg
    have hnot_pos : ¬ 0 < c i x := not_lt.mpr hi_neg.le
    simp [μ, hnot_pos, hi_neg]
  · intro i hi_zero
    have hnot_pos : ¬ 0 < c i x := by simpa [hi_zero]
    have hnot_neg : ¬ c i x < 0 := by simpa [hi_zero]
    simp [μ, hnot_pos, hnot_neg, hi_zero]

variable {ι : Type*} (s : Finset ι) (c : ι → E → ℝ) (x : E)

/-- The coefficient box is the product of the coordinate
singleton or interval constraints dictated by the signs of `c i x`. -/
theorem absoluteSumCoefficients_eq_pi :
    absoluteSumCoefficients s c x =
      Set.pi Set.univ
        (fun i : ↑s ↦
          if 0 < c i x then
            ({1} : Set ℝ)
          else if c i x < 0 then
            ({-1} : Set ℝ)
          else
            Set.Icc (-1 : ℝ) 1) := by
  ext μ
  constructor
  · intro hμ
    rcases hμ with ⟨hpos, hneg, hzero⟩
    intro i _
    by_cases hi_pos : 0 < c i x
    · simpa [hi_pos, hpos i hi_pos]
    · by_cases hi_neg : c i x < 0
      · simpa [hi_pos, hi_neg, hneg i hi_neg]
      · have hi_zero : c i x = 0 := by linarith
        simpa [hi_pos, hi_neg, hi_zero] using hzero i hi_zero
  · intro hμ
    refine ⟨?_, ?_, ?_⟩
    · intro i hi_pos
      have hi_mem := hμ i (by simp)
      simpa [hi_pos] using hi_mem
    · intro i hi_neg
      have hi_mem := hμ i (by simp)
      have hi_not_pos : ¬ 0 < c i x := not_lt.mpr hi_neg.le
      simpa [hi_not_pos, hi_neg] using hi_mem
    · intro i hi_zero
      have hi_mem := hμ i (by simp)
      have hi_not_pos : ¬ 0 < c i x := by simpa [hi_zero]
      have hi_not_neg : ¬ c i x < 0 := by simpa [hi_zero]
      simpa [hi_not_pos, hi_not_neg, hi_zero] using hi_mem

/-- The coefficient box is convex because each coordinate is
either a singleton or the interval `[-1, 1]`. -/
theorem convex_absoluteSumCoefficients :
    Convex ℝ (absoluteSumCoefficients s c x) := by
  rw [absoluteSumCoefficients_eq_pi (s := s) (c := c) (x := x)]
  refine convex_pi ?_
  intro i _
  by_cases hi_pos : 0 < c i x
  · simp [hi_pos, convex_singleton]
  · by_cases hi_neg : c i x < 0
    · simp [hi_pos, hi_neg, convex_singleton]
    · simp [hi_pos, hi_neg, convex_Icc]

/-- The coefficient box is compact, as it is a finite product
of compact singleton or interval factors. -/
theorem isCompact_absoluteSumCoefficients :
    IsCompact (absoluteSumCoefficients s c x) := by
  rw [absoluteSumCoefficients_eq_pi (s := s) (c := c) (x := x)]
  refine isCompact_univ_pi ?_
  intro i
  by_cases hi_pos : 0 < c i x
  · simp [hi_pos, isCompact_singleton]
  · by_cases hi_neg : c i x < 0
    · simp [hi_pos, hi_neg, isCompact_singleton]
    · simp [hi_pos, hi_neg, isCompact_Icc]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite sum of absolute values of scalar fields that are `C¹` at `x` is locally Lipschitz
at `x`. -/
theorem locallyLipschitzAt_absoluteSum_of_contDiffAt
    {ι : Type*}
    (s : Finset ι)
    (c : ι → E → ℝ)
    (x : E)
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x) :
    LocallyLipschitzAt (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x := by
  -- Transfer the `C¹` hypothesis to each absolute-value summand, then sum the local witnesses.
  simpa using
    LocallyLipschitzAt.finsetSum_real s (fun i y ↦ |c i y|) x
      (fun i hi ↦ LocallyLipschitzAt.abs_real ((hC1 i hi).locallyLipschitzAt))

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The absolute-sum target set is nonempty because the
coefficient box already contains a canonical sign choice. -/
private theorem absoluteSum_target_nonempty {ι : Type*} [CompleteSpace E]
    (s : Finset ι) (c : ι → E → ℝ) (x : E) :
    ((fun μ : ↑s → ℝ ↦
        Finset.sum s.attach (fun i ↦ μ i • toDual ℝ E (gradient (c i) x))) ''
      absoluteSumCoefficients s c x).Nonempty := by
  rcases absoluteSumCoefficients_nonempty (E := E) s c x with ⟨μ, hμ⟩
  exact ⟨_, ⟨μ, hμ, rfl⟩⟩

variable [CompleteSpace E]

variable {ι : Type*} (s : Finset ι) (c : ι → E → ℝ) (x : E)

/-- If `f x > 0`, then the absolute-value quotient agrees
with the branch quotient near `x`, so it converges to the gradient pairing. -/
private theorem abs_comp_constantBaseQuotient_tendsto_pos
    {f : E → ℝ} {x d : E} (hf : ContDiffAt ℝ 1 f x) (hx : 0 < f x) :
    Filter.Tendsto
      (fun t : ℝ ↦ ((|f (x + t • d)| - |f x|) / t : ℝ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((toDual ℝ E (gradient f x)) d)) := by
  have hstep : ContinuousAt (fun t : ℝ ↦ x + t • d) (0 : ℝ) :=
    continuous_const.continuousAt.add (continuous_id.smul continuous_const).continuousAt
  have hstep_tendsto :
      Filter.Tendsto (fun t : ℝ ↦ x + t • d)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds x) := by
    simpa [zero_smul] using hstep.tendsto.mono_left nhdsWithin_le_nhds
  have hline :
      Filter.Tendsto (fun t : ℝ ↦ f (x + t • d))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (f x)) := by
    exact hf.continuousAt.tendsto.comp hstep_tendsto
  have hEventuallyPos :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < f (x + t • d) := by
    -- Continuity keeps the branch on the same positive side for sufficiently small `t > 0`.
    exact hline (Ioi_mem_nhds hx)
  have hEventuallyEq :
      (fun t : ℝ ↦ ((|f (x + t • d)| - |f x|) / t : ℝ)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun t : ℝ ↦ ((f (x + t • d) - f x) / t : ℝ) := by
    -- Once both base and nearby values are positive, `|f|` is just `f`.
    filter_upwards [hEventuallyPos] with t ht_pos
    simp [abs_of_pos hx, abs_of_pos ht_pos]
  -- Replace the absolute-value quotient by the smooth branch quotient and reuse the slope limit.
  refine Filter.Tendsto.congr' hEventuallyEq.symm ?_
  simpa only [toDual_gradient] using hf.constantBaseQuotient_tendsto_fderiv (d := d)

/-- If `f x < 0`, then the absolute-value quotient agrees
with the quotient of `-f` near `x`, so it converges to the negated gradient pairing. -/
private theorem abs_comp_constantBaseQuotient_tendsto_neg
    {f : E → ℝ} {x d : E} (hf : ContDiffAt ℝ 1 f x) (hx : f x < 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ ((|f (x + t • d)| - |f x|) / t : ℝ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (-((toDual ℝ E (gradient f x)) d))) := by
  have hstep : ContinuousAt (fun t : ℝ ↦ x + t • d) (0 : ℝ) :=
    continuous_const.continuousAt.add (continuous_id.smul continuous_const).continuousAt
  have hstep_tendsto :
      Filter.Tendsto (fun t : ℝ ↦ x + t • d)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds x) := by
    simpa [zero_smul] using hstep.tendsto.mono_left nhdsWithin_le_nhds
  have hline :
      Filter.Tendsto (fun t : ℝ ↦ f (x + t • d))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (f x)) := by
    exact hf.continuousAt.tendsto.comp hstep_tendsto
  have hEventuallyNeg :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f (x + t • d) < 0 := by
    -- Continuity keeps the branch on the same negative side for sufficiently small `t > 0`.
    exact hline (Iio_mem_nhds hx)
  have hEventuallyEq :
      (fun t : ℝ ↦ ((|f (x + t • d)| - |f x|) / t : ℝ)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun t : ℝ ↦ -((f (x + t • d) - f x) / t : ℝ) := by
    -- On the negative branch, `|f| = -f`, so the quotient picks up one global minus sign.
    filter_upwards [hEventuallyNeg] with t ht_neg
    have hrewrite :
        ((-f (x + t • d) - -f x) / t : ℝ) = -((f (x + t • d) - f x) / t : ℝ) := by
      ring
    simpa [abs_of_neg hx, abs_of_neg ht_neg] using hrewrite
  have hneg :
      Filter.Tendsto
        (fun t : ℝ ↦ -((f (x + t • d) - f x) / t : ℝ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (-((toDual ℝ E (gradient f x)) d))) := by
    -- Negation commutes with taking limits in the scalar codomain.
    simpa only [toDual_gradient] using
      (hf.constantBaseQuotient_tendsto_fderiv (d := d)).neg
  exact Filter.Tendsto.congr' hEventuallyEq.symm hneg

/-- If `f x = 0`, then the absolute-value quotient is the
absolute value of the branch quotient, so it converges to the absolute gradient pairing. -/
private theorem abs_comp_constantBaseQuotient_tendsto_zero
    {f : E → ℝ} {x d : E} (hf : ContDiffAt ℝ 1 f x) (hx : f x = 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ ((|f (x + t • d)| - |f x|) / t : ℝ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds |(toDual ℝ E (gradient f x)) d|) := by
  have hEventuallyEq :
      (fun t : ℝ ↦ ((|f (x + t • d)| - |f x|) / t : ℝ)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun t : ℝ ↦ |((f (x + t • d) - f x) / t : ℝ)| := by
    -- At a zero base value and positive times, the absolute quotient is exactly the absolute
    -- value of the branch quotient.
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    simp [hx, abs_div, abs_of_pos ht_pos]
  have habs :
      Filter.Tendsto
        (fun t : ℝ ↦ |((f (x + t • d) - f x) / t : ℝ)|)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds |(toDual ℝ E (gradient f x)) d|) := by
    -- Absolute value is continuous on `ℝ`, so it preserves the branch-quotient limit.
    simpa only [toDual_gradient] using
      (hf.constantBaseQuotient_tendsto_fderiv (d := d)).abs
  exact Filter.Tendsto.congr' hEventuallyEq.symm habs

/-- The fixed-base quotient of `|f|` tends to the support
value dictated by the sign of `f x`. -/
private theorem abs_comp_constantBaseQuotient_tendsto_support
    {f : E → ℝ} {x d : E} (hf : ContDiffAt ℝ 1 f x) :
    (0 < f x →
      Filter.Tendsto
        (fun t : ℝ ↦ ((|f (x + t • d)| - |f x|) / t : ℝ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds ((toDual ℝ E (gradient f x)) d))) ∧
    (f x < 0 →
      Filter.Tendsto
        (fun t : ℝ ↦ ((|f (x + t • d)| - |f x|) / t : ℝ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (-((toDual ℝ E (gradient f x)) d)))) ∧
    (f x = 0 →
      Filter.Tendsto
        (fun t : ℝ ↦ ((|f (x + t • d)| - |f x|) / t : ℝ))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds |(toDual ℝ E (gradient f x)) d|)) := by
  constructor
  · intro hx
    -- Positive base values use the stable positive branch.
    exact abs_comp_constantBaseQuotient_tendsto_pos hf hx
  constructor
  · intro hx
    -- Negative base values use the stable negative branch.
    exact abs_comp_constantBaseQuotient_tendsto_neg hf hx
  · intro hx
    -- Zero base values collapse to the absolute-value limit of the smooth quotient.
    exact abs_comp_constantBaseQuotient_tendsto_zero hf hx

/-- For a `C¹` scalar field, negating the branch negates the
Clarke directional derivative. -/
private theorem clarkeDirectionalDerivReal_neg_of_contDiffAt
    {f : E → ℝ} {x d : E} (hf : ContDiffAt ℝ 1 f x) :
    clarkeDirectionalDerivReal (fun y ↦ -f y) x d = -((toDual ℝ E (gradient f x)) d) := by
  change clarkeDirectionalDerivReal (-f) x d = -((toDual ℝ E (gradient f x)) d)
  have hneg : ContDiffAt ℝ 1 (-f) x := hf.neg
  calc
    clarkeDirectionalDerivReal (-f) x d = fderiv ℝ (-f) x d :=
      hneg.clarkeDirectionalDerivReal_eq_fderiv
    _ = -((toDual ℝ E (gradient f x)) d) := by
      simp only [fderiv_neg, toDual_gradient, neg_apply]

/-- The Clarke directional derivative of `|f|` is the
branch support selected by the sign of `f x`. -/
theorem clarkeDirectionalDerivReal_abs_eq_branchSupport
    {f : E → ℝ} {x d : E} (hf : ContDiffAt ℝ 1 f x) :
    clarkeDirectionalDerivReal (fun y ↦ |f y|) x d =
      if 0 < f x then
        (toDual ℝ E (gradient f x)) d
      else if f x < 0 then
        -((toDual ℝ E (gradient f x)) d)
      else
        |(toDual ℝ E (gradient f x)) d| := by
  by_cases hpos : 0 < f x
  · have hlocal_abs : LocallyLipschitzAt (fun y ↦ |f y|) x :=
      LocallyLipschitzAt.abs_real hf.locallyLipschitzAt
    have hpos_pre : {y : E | 0 < f y} ∈ nhds x :=
      hf.continuousAt (Ioi_mem_nhds hpos)
    rcases Metric.nhds_basis_closedBall.mem_iff.1 hpos_pre with ⟨ε, hε, hεball⟩
    have hEq : Set.EqOn (fun y ↦ |f y|) f (Metric.closedBall x ε) := by
      intro y hy
      have hy_pos : 0 < f y := by simpa using hεball hy
      simp [abs_of_pos hy_pos]
    -- On a neighborhood where `f` stays positive, `|f|` is exactly `f`.
    have hE :
        (((clarkeDirectionalDerivReal (fun y ↦ |f y|) x d : ℝ)) : EReal) =
          ((((toDual ℝ E (gradient f x)) d : ℝ)) : EReal) := by
      rw [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt (fun y ↦ |f y|) x d hlocal_abs]
      rw [clarkeDirectionalDeriv_eq_of_eqOn_closedBall (x := x) (d := d) hε hEq]
      rw [← coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt f x d hf.locallyLipschitzAt]
      exact_mod_cast (show clarkeDirectionalDerivReal f x d = (toDual ℝ E (gradient f x)) d by
        simpa only [toDual_gradient] using hf.clarkeDirectionalDerivReal_eq_fderiv (d := d))
    have hreal :
        clarkeDirectionalDerivReal (fun y ↦ |f y|) x d = (toDual ℝ E (gradient f x)) d := by
      exact_mod_cast hE
    simpa [hpos] using hreal
  · by_cases hneg : f x < 0
    · have hlocal_abs : LocallyLipschitzAt (fun y ↦ |f y|) x :=
        LocallyLipschitzAt.abs_real hf.locallyLipschitzAt
      have hlocal_neg : LocallyLipschitzAt (fun y ↦ -f y) x :=
        LocallyLipschitzAt.neg hf.locallyLipschitzAt
      have hneg_pre : {y : E | f y < 0} ∈ nhds x :=
        hf.continuousAt (Iio_mem_nhds hneg)
      rcases Metric.nhds_basis_closedBall.mem_iff.1 hneg_pre with ⟨ε, hε, hεball⟩
      have hEq : Set.EqOn (fun y ↦ |f y|) (fun y ↦ -f y) (Metric.closedBall x ε) := by
        intro y hy
        have hy_neg : f y < 0 := by simpa using hεball hy
        simp [abs_of_neg hy_neg]
      -- On a neighborhood where `f` stays negative, `|f|` is exactly `-f`.
      have hE :
          (((clarkeDirectionalDerivReal (fun y ↦ |f y|) x d : ℝ)) : EReal) =
            (((-((toDual ℝ E (gradient f x)) d) : ℝ)) : EReal) := by
        rw [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt (fun y ↦ |f y|) x d hlocal_abs]
        rw [clarkeDirectionalDeriv_eq_of_eqOn_closedBall (x := x) (d := d) hε hEq]
        rw [← coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt (fun y ↦ -f y) x d hlocal_neg]
        exact_mod_cast clarkeDirectionalDerivReal_neg_of_contDiffAt (x := x) (d := d) hf
      have hreal :
          clarkeDirectionalDerivReal (fun y ↦ |f y|) x d = -((toDual ℝ E (gradient f x)) d) := by
        exact_mod_cast hE
      simpa [hpos, hneg] using hreal
    · have hzero : f x = 0 := by linarith
      have hlocal_abs : LocallyLipschitzAt (fun y ↦ |f y|) x :=
        LocallyLipschitzAt.abs_real hf.locallyLipschitzAt
      let l : Filter (E × ℝ) :=
        nhdsWithin ((x : E), (0 : ℝ)) (clarkeDirectionalDerivWithinDomain Set.univ d)
      let qabs : E × ℝ → EReal :=
        fun p ↦ (((|f (p.1 + p.2 • d)| - |f p.1|) / p.2 : ℝ) : EReal)
      let qfAbs : E × ℝ → EReal :=
        fun p ↦ ((|((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ)| : ℝ) : EReal)
      have hl_ne : l.NeBot := wholeSpaceClarkePairFilter_neBot x d
      have hqabs_le : qabs ≤ᶠ[l] qfAbs := by
        -- The reverse triangle inequality bounds the absolute-value quotient by the absolute
        -- value of the smooth quotient on the whole Clarke pair filter.
        filter_upwards [self_mem_nhdsWithin] with p hp
        have hp_pos : 0 < p.2 := (mem_clarkeDirectionalDerivWithinDomain.mp hp).2.1
        have hnum :
            |f (p.1 + p.2 • d)| - |f p.1| ≤ |f (p.1 + p.2 • d) - f p.1| := by
          exact (abs_le.mp (abs_abs_sub_abs_le_abs_sub (f (p.1 + p.2 • d)) (f p.1))).2
        have hreal :
            ((|f (p.1 + p.2 • d)| - |f p.1|) / p.2 : ℝ) ≤
              |((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ)| := by
          calc
            ((|f (p.1 + p.2 • d)| - |f p.1|) / p.2 : ℝ)
                ≤ |f (p.1 + p.2 • d) - f p.1| / p.2 := by
                    exact div_le_div_of_nonneg_right hnum hp_pos.le
              _ = |((f (p.1 + p.2 • d) - f p.1) / p.2 : ℝ)| := by
                  rw [abs_div, abs_of_pos hp_pos]
        dsimp [qabs, qfAbs]
        exact_mod_cast hreal
      have hsmooth :
          Filter.Tendsto (fun p : E × ℝ ↦ (f (p.1 + p.2 • d) - f p.1) / p.2) l
            (nhds ((toDual ℝ E (gradient f x)) d)) := by
        simpa only [toDual_gradient] using hf.clarkeQuotient_tendsto_fderiv (d := d)
      have hqfAbs_tendsto :
          Filter.Tendsto qfAbs l
            (nhds ((((|(toDual ℝ E (gradient f x)) d| : ℝ))) : EReal)) := by
        -- The smooth quotient tends to the gradient pairing, and absolute value is continuous.
        simpa [qfAbs, l] using
          (EReal.tendsto_coe).2
            (Filter.Tendsto.abs hsmooth)
      have hupperE :
          (((clarkeDirectionalDerivReal (fun y ↦ |f y|) x d : ℝ)) : EReal) ≤
            ((((|(toDual ℝ E (gradient f x)) d| : ℝ))) : EReal) := by
        rw [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt (fun y ↦ |f y|) x d hlocal_abs,
          clarkeDirectionalDeriv_eq_limsup]
        calc
          Filter.limsup qabs l ≤ Filter.limsup qfAbs l := Filter.limsup_le_limsup hqabs_le
          _ = ((((|(toDual ℝ E (gradient f x)) d| : ℝ))) : EReal) := by
                simpa [l] using @Filter.Tendsto.limsup_eq EReal (E × ℝ) _ _ _ l _ _ hl_ne hqfAbs_tendsto
      have hconst_tendsto :
          Filter.Tendsto
            (fun t : ℝ ↦
              ((|f (x + t • d)| - |f x|) / t : ℝ))
            (nhdsWithin (0 : ℝ) (Set.Ioi 0))
            (nhds |(toDual ℝ E (gradient f x)) d|) :=
        (abs_comp_constantBaseQuotient_tendsto_support (x := x) (d := d) hf).2.2 hzero
      have hconstE :
          Filter.limsup
              (fun t : ℝ ↦
                ((((|f (x + t • d)| - |f x|) / t : ℝ)) : EReal))
              (nhdsWithin (0 : ℝ) (Set.Ioi 0)) =
            ((((|(toDual ℝ E (gradient f x)) d| : ℝ))) : EReal) := by
        simpa using ((EReal.tendsto_coe).2 hconst_tendsto).limsup_eq
      have hlowerE :
          ((((|(toDual ℝ E (gradient f x)) d| : ℝ))) : EReal) ≤
            (((clarkeDirectionalDerivReal (fun y ↦ |f y|) x d : ℝ)) : EReal) := by
        calc
          ((((|(toDual ℝ E (gradient f x)) d| : ℝ))) : EReal) =
              Filter.limsup
                (fun t : ℝ ↦
                  ((((|f (x + t • d)| - |f x|) / t : ℝ)) : EReal))
                (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
                  symm
                  exact hconstE
          _ ≤ (fun y ↦ |f y|)ᵒ(x; d) := by
                simpa using
                  constantBaseQuotient_limsup_le_clarkeDirectionalDeriv (f := fun y ↦ |f y|) x d
          _ = (((clarkeDirectionalDerivReal (fun y ↦ |f y|) x d : ℝ)) : EReal) := by
                symm
                exact coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt
                  (fun y ↦ |f y|) x d hlocal_abs
      -- The lower bound comes from the fixed-base quotient, while the upper bound comes from the
      -- full Clarke quotient estimate.
      have hupper :
          clarkeDirectionalDerivReal (fun y ↦ |f y|) x d ≤ |(toDual ℝ E (gradient f x)) d| := by
        exact_mod_cast hupperE
      have hlower :
          |(toDual ℝ E (gradient f x)) d| ≤ clarkeDirectionalDerivReal (fun y ↦ |f y|) x d := by
        exact_mod_cast hlowerE
      simpa [hpos, hneg] using le_antisymm hupper hlower

/-- The Clarke directional derivative of the finite absolute
sum is exactly the sum of the branch-support values of the summands. -/
theorem clarkeDirectionalDerivReal_absoluteSum_eq_support_sum
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x) (d : E) :
    clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d =
      Finset.sum s (fun i ↦
        if 0 < c i x then
          (toDual ℝ E (gradient (c i) x)) d
        else if c i x < 0 then
          -((toDual ℝ E (gradient (c i) x)) d)
        else
          |(toDual ℝ E (gradient (c i) x)) d|) := by
  have hlocal_abs :
      ∀ i ∈ s, LocallyLipschitzAt (fun y ↦ |c i y|) x := by
    intro i hi
    exact LocallyLipschitzAt.abs_real ((hC1 i hi).locallyLipschitzAt)
  have hlocal_sum :
      LocallyLipschitzAt (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x :=
    locallyLipschitzAt_absoluteSum_of_contDiffAt s c x hC1
  have hupper :
      clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d ≤
        Finset.sum s (fun i ↦
          if 0 < c i x then
            (toDual ℝ E (gradient (c i) x)) d
          else if c i x < 0 then
            -((toDual ℝ E (gradient (c i) x)) d)
          else
            |(toDual ℝ E (gradient (c i) x)) d|) := by
    calc
      clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d
          ≤ Finset.sum s (fun i ↦ clarkeDirectionalDerivReal (fun y ↦ |c i y|) x d) := by
              exact clarkeDirectionalDerivReal_finsetSum_le_of_locallyLipschitzAt s (fun i y ↦ |c i y|) x d hlocal_abs
      _ = Finset.sum s (fun i ↦
            if 0 < c i x then
              (toDual ℝ E (gradient (c i) x)) d
            else if c i x < 0 then
              -((toDual ℝ E (gradient (c i) x)) d)
            else
              |(toDual ℝ E (gradient (c i) x)) d|) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact clarkeDirectionalDerivReal_abs_eq_branchSupport (x := x) (d := d) (hC1 i hi)
  let qsum : ℝ → ℝ :=
    fun t ↦
      ((Finset.sum s (fun i ↦ |c i (x + t • d)|) - Finset.sum s (fun i ↦ |c i x|)) / t : ℝ)
  have hqsum_eq :
      qsum =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun t ↦ Finset.sum s (fun i ↦ ((|c i (x + t • d)| - |c i x|) / t : ℝ)) := by
    -- The fixed-base quotient of the sum is the sum of the fixed-base quotients.
    filter_upwards [self_mem_nhdsWithin] with t ht
    change
      ((Finset.sum s (fun i ↦ |c i (x + t • d)|) - Finset.sum s (fun i ↦ |c i x|)) / t : ℝ) =
        Finset.sum s (fun i ↦ ((|c i (x + t • d)| - |c i x|) / t : ℝ))
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_div]
  let support : ℝ :=
    Finset.sum s (fun i ↦
      if 0 < c i x then
        (toDual ℝ E (gradient (c i) x)) d
      else if c i x < 0 then
        -((toDual ℝ E (gradient (c i) x)) d)
      else
        |(toDual ℝ E (gradient (c i) x)) d|)
  have hqsum_tendsto :
      Filter.Tendsto qsum (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds support) := by
    refine Filter.Tendsto.congr' hqsum_eq.symm ?_
    exact tendsto_finsetSum _ fun i hi ↦ by
      rcases abs_comp_constantBaseQuotient_tendsto_support (x := x) (d := d) (hC1 i hi) with
        ⟨hpos, hneg, hzero⟩
      by_cases hi_pos : 0 < c i x
      · simpa [hi_pos] using hpos hi_pos
      · by_cases hi_neg : c i x < 0
        · simpa [hi_pos, hi_neg] using hneg hi_neg
        · have hi_zero : c i x = 0 := by linarith
          simpa [hi_pos, hi_neg, hi_zero] using hzero hi_zero
  have hqsumE :
      Filter.limsup (fun t ↦ ((qsum t : ℝ) : EReal)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) =
        ((support : ℝ) : EReal) := by
    simpa using ((EReal.tendsto_coe).2 hqsum_tendsto).limsup_eq
  have hlowerE :
      ((support : ℝ) : EReal) ≤
        (((clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d : ℝ)) : EReal) := by
    calc
      (((Finset.sum s (fun i ↦
          if 0 < c i x then
            (toDual ℝ E (gradient (c i) x)) d
          else if c i x < 0 then
            -((toDual ℝ E (gradient (c i) x)) d)
          else
            |(toDual ℝ E (gradient (c i) x)) d|) : ℝ)) : EReal) =
          Filter.limsup (fun t ↦ ((qsum t : ℝ) : EReal)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
            symm
            exact hqsumE
      _ ≤ (fun y ↦ Finset.sum s (fun i ↦ |c i y|))ᵒ(x; d) := by
            simpa [qsum] using
              constantBaseQuotient_limsup_le_clarkeDirectionalDeriv
                (f := fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d
      _ = (((clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d : ℝ)) : EReal) := by
            symm
            exact coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt
              (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d hlocal_sum
  -- The fixed-base quotient lower bound and the full Clarke-sum upper bound meet at the same
  -- support value.
  have hlower :
      support ≤ clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d := by
    exact_mod_cast hlowerE
  simpa [support] using le_antisymm hupper hlower

/-- If `c i` is continuously differentiable at `x` for every
`i` in a finite family `s` and `f̄(x) = ∑_(i ∈ s) |c i x|`, then the Clarke differential
`∂ f̄(x)` consists of the finite combinations `∑_(i ∈ s) μ_i ∇ c_i(x)` for coefficient families
`μ : ↑s → ℝ`, where `μ_i = 1` when `c_i(x) > 0`, `μ_i = -1` when `c_i(x) < 0`, and
`μ_i ∈ [-1, 1]` when `c_i(x) = 0`. -/
theorem clarkeDifferential_absoluteSum
    (hC1 : ∀ i ∈ s, ContDiffAt ℝ 1 (c i) x) :
    clarkeDifferential (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x =
      (fun μ : ↑s → ℝ ↦
        Finset.sum s.attach (fun i ↦ μ i • toDual ℝ E (gradient (c i) x))) ''
        absoluteSumCoefficients s c x := by
  classical
  let g : ↑s → (StrongDual ℝ E) := fun i ↦ toDual ℝ E (gradient (c i) x)
  let targetStrong : (↑s → ℝ) → (StrongDual ℝ E) :=
    fun μ ↦ Finset.sum s.attach (fun i ↦ μ i • g i)
  let targetWeak : (↑s → ℝ) → (WeakDual ℝ E) :=
    fun μ ↦ Finset.sum s.attach (fun i ↦ μ i • StrongDual.toWeakDual (g i))
  let S : Set (WeakDual ℝ E) := targetWeak '' absoluteSumCoefficients s c x
  have hlocal_sum :
      LocallyLipschitzAt (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x :=
    locallyLipschitzAt_absoluteSum_of_contDiffAt s c x hC1
  have hcoeff_conv : Convex ℝ (absoluteSumCoefficients s c x) :=
    convex_absoluteSumCoefficients (s := s) (c := c) (x := x)
  have htargetWeak_cont : Continuous targetWeak := by
    -- The target map is a finite sum of coordinate evaluations scaled by fixed gradients.
    change Continuous (fun μ : ↑s → ℝ ↦
      Finset.sum s.attach (fun i ↦ μ i • StrongDual.toWeakDual (g i)))
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hS_conv : Convex ℝ S := by
    intro ξ hξ η hη a b ha hb hab
    rcases hξ with ⟨μ, hμ, rfl⟩
    rcases hη with ⟨ν, hν, rfl⟩
    refine ⟨a • μ + b • ν, hcoeff_conv hμ hν ha hb hab, ?_⟩
    -- The image map is affine-linear in the coefficient vector.
    apply (WeakDual.toStrongDual_inj _ _).mp
    ext d'
    simp [S, targetWeak, Finset.sum_add_distrib, add_smul, smul_smul, smul_eq_mul,
      Finset.mul_sum, mul_add, add_mul, mul_assoc, mul_comm, mul_left_comm]
  have hS_compact : IsCompact S := by
    simpa [S] using
      (isCompact_absoluteSumCoefficients (s := s) (c := c) (x := x)).image htargetWeak_cont
  have hS_closed : IsClosed S := hS_compact.isClosed
  apply Set.Subset.antisymm
  · intro ξ hξ
    have hξ_mem : StrongDual.toWeakDual ξ ∈ S := by
      rw [WeakDual.mem_closedConvex_iff_eval hS_conv hS_closed]
      intro d
      let μd : ↑s → ℝ := fun i ↦
        if 0 < c i x then
          1
        else if c i x < 0 then
          -1
        else if 0 ≤ g i d then
          1
        else
          -1
      have hμd : μd ∈ absoluteSumCoefficients s c x := by
        refine ⟨?_, ?_, ?_⟩
        · intro i hi_pos
          simp [μd, hi_pos, not_lt.mpr hi_pos.le]
        · intro i hi_neg
          have hi_not_pos : ¬ 0 < c i x := not_lt.mpr hi_neg.le
          simp [μd, hi_not_pos, hi_neg]
        · intro i hi_zero
          have hi_not_pos : ¬ 0 < c i x := by simpa [hi_zero]
          have hi_not_neg : ¬ c i x < 0 := by simpa [hi_zero]
          by_cases hgd : 0 ≤ g i d
          · simp [μd, hi_not_pos, hi_not_neg, hi_zero, hgd]
          · have hgd_lt : g i d < 0 := lt_of_not_ge hgd
            simp [μd, hi_not_pos, hi_not_neg, hi_zero, hgd, hgd_lt]
      refine ⟨targetWeak μd, ⟨μd, hμd, rfl⟩, ?_⟩
      have hξ_support :
          ξ d ≤ clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d := by
        -- Transport the generalized-gradient inequality to the real-valued support surface.
        have hξE :
            (((ξ d : ℝ)) : EReal) ≤
              (((clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d : ℝ)) :
                EReal) := by
          simpa [coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt
            (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d hlocal_sum] using
            (mem_clarkeDifferential_iff (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x ξ).1 hξ d
        exact_mod_cast hξE
      have hμd_eval :
          targetWeak μd d =
            Finset.sum s.attach (fun i ↦
              if 0 < c i x then
                g i d
              else if c i x < 0 then
                -(g i d)
              else
                |g i d|) := by
        -- The chosen coefficient vector realizes the branch-support value coordinatewise.
        calc
          targetWeak μd d = Finset.sum s.attach (fun i ↦ (μd i • g i) d) := by
                change WeakDual.toStrongDual (targetWeak μd) d =
                  Finset.sum s.attach (fun i ↦ (μd i • g i) d)
                simp [targetWeak]
          _ = Finset.sum s.attach (fun i ↦ μd i * g i d) := by
                simp [smul_eq_mul]
          _ = Finset.sum s.attach (fun i ↦
                if 0 < c i x then
                  g i d
                else if c i x < 0 then
                  -(g i d)
                else
                  |g i d|) := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  by_cases hi_pos : 0 < c i x
                  · simp [targetWeak, μd, hi_pos, g, smul_eq_mul]
                  · by_cases hi_neg : c i x < 0
                    · simp [targetWeak, μd, hi_pos, hi_neg, g, smul_eq_mul]
                    · have hi_zero : c i x = 0 := by linarith
                      by_cases hgd : 0 ≤ g i d
                      · simp [μd, hi_pos, hi_neg, hi_zero, hgd, abs_of_nonneg hgd]
                      · have hgd_lt : g i d < 0 := lt_of_not_ge hgd
                        simp [μd, hi_pos, hi_neg, hi_zero, hgd, hgd_lt, abs_of_neg hgd_lt]
      calc
        (StrongDual.toWeakDual ξ) d = ξ d := by rfl
        _ ≤ clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d := hξ_support
        _ = Finset.sum s.attach (fun i ↦
              if 0 < c i x then
                g i d
              else if c i x < 0 then
                -(g i d)
              else
                |g i d|) := by
              have hsupport_attach :
                  clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d =
                    Finset.sum s.attach (fun i ↦
                      if 0 < c i x then
                        g i d
                      else if c i x < 0 then
                        -(g i d)
                      else
                        |g i d|) := by
                    calc
                      clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d =
                          Finset.sum s (fun i ↦
                            if 0 < c i x then
                              (toDual ℝ E (gradient (c i) x)) d
                            else if c i x < 0 then
                              -((toDual ℝ E (gradient (c i) x)) d)
                            else
                              |(toDual ℝ E (gradient (c i) x)) d|) := by
                            exact clarkeDirectionalDerivReal_absoluteSum_eq_support_sum
                              (s := s) (c := c) (x := x) hC1 d
                      _ = Finset.sum s.attach (fun i ↦
                            if 0 < c i x then
                              g i d
                            else if c i x < 0 then
                              -(g i d)
                            else
                              |g i d|) := by
                            simpa [g] using
                              (Finset.sum_attach (s := s) (f := fun i ↦
                                if 0 < c i x then
                                  (toDual ℝ E (gradient (c i) x)) d
                                else if c i x < 0 then
                                  -((toDual ℝ E (gradient (c i) x)) d)
                                else
                                  |(toDual ℝ E (gradient (c i) x)) d|)).symm
              exact hsupport_attach
        _ = targetWeak μd d := hμd_eval.symm
    rcases hξ_mem with ⟨μ, hμ, hμeq⟩
    have hstrong_eq :
        targetStrong μ = ξ := by
      apply (StrongDual.toWeakDual_inj _ _).1
      simpa [targetStrong, targetWeak, g] using hμeq
    exact ⟨μ, hμ, hstrong_eq⟩
  · rintro ξ ⟨μ, hμ, rfl⟩
    rw [mem_clarkeDifferential_iff]
    intro d
    have hscalar :
        ∀ i : ↑s,
          μ i * g i d ≤
            if 0 < c i x then
              g i d
            else if c i x < 0 then
              -(g i d)
            else
              |g i d| := by
      intro i
      rcases hμ with ⟨hpos, hneg, hzero⟩
      by_cases hi_pos : 0 < c i x
      · simp [g, hi_pos, hpos i hi_pos]
      · by_cases hi_neg : c i x < 0
        · have hi_not_pos : ¬ 0 < c i x := not_lt.mpr hi_neg.le
          simp [g, hi_not_pos, hi_neg, hneg i hi_neg]
        · have hi_zero : c i x = 0 := by linarith
          have hμIcc : μ i ∈ Set.Icc (-1 : ℝ) 1 := hzero i hi_zero
          have hμabs : |μ i| ≤ 1 := by
            rcases hμIcc with ⟨hlo, hhi⟩
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          calc
            μ i * g i d ≤ |μ i * g i d| := le_abs_self _
            _ = |μ i| * |g i d| := by rw [abs_mul]
            _ ≤ 1 * |g i d| := by
                  exact mul_le_mul_of_nonneg_right hμabs (abs_nonneg _)
            _ = |g i d| := by ring
            _ = if 0 < c i x then g i d else if c i x < 0 then -(g i d) else |g i d| := by
                  simp [hi_pos, hi_neg, hi_zero]
    have hsum_real :
        (Finset.sum s.attach (fun i ↦ μ i * g i d) : ℝ) ≤
          clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d := by
      calc
        (Finset.sum s.attach (fun i ↦ μ i * g i d) : ℝ)
            ≤ Finset.sum s.attach (fun i ↦
                if 0 < c i x then
                  g i d
                else if c i x < 0 then
                  -(g i d)
                else
                  |g i d|) := by
                  exact Finset.sum_le_sum fun i hi ↦ hscalar i
        _ = clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d := by
              have hsupport_attach :
                  clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d =
                    Finset.sum s.attach (fun i ↦
                      if 0 < c i x then
                        g i d
                      else if c i x < 0 then
                        -(g i d)
                      else
                        |g i d|) := by
                    calc
                      clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d =
                          Finset.sum s (fun i ↦
                            if 0 < c i x then
                              (toDual ℝ E (gradient (c i) x)) d
                            else if c i x < 0 then
                              -((toDual ℝ E (gradient (c i) x)) d)
                            else
                              |(toDual ℝ E (gradient (c i) x)) d|) := by
                            exact clarkeDirectionalDerivReal_absoluteSum_eq_support_sum
                              (s := s) (c := c) (x := x) hC1 d
                      _ = Finset.sum s.attach (fun i ↦
                            if 0 < c i x then
                              g i d
                            else if c i x < 0 then
                              -(g i d)
                            else
                              |g i d|) := by
                            simpa [g] using
                              (Finset.sum_attach (s := s) (f := fun i ↦
                                if 0 < c i x then
                                  (toDual ℝ E (gradient (c i) x)) d
                                else if c i x < 0 then
                                  -((toDual ℝ E (gradient (c i) x)) d)
                                else
                                  |(toDual ℝ E (gradient (c i) x)) d|)).symm
              exact hsupport_attach.symm
    -- Compare the chosen coefficient combination with the exact support identity for the
    -- absolute sum.
    have hsumE :
        (((Finset.sum s.attach (fun i ↦ μ i * g i d) : ℝ)) : EReal) ≤
          (fun y ↦ Finset.sum s (fun i ↦ |c i y|))ᵒ(x; d) := by
      calc
        (((Finset.sum s.attach (fun i ↦ μ i * g i d) : ℝ)) : EReal) ≤
            (((clarkeDirectionalDerivReal (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d : ℝ)) :
              EReal) := by
              exact_mod_cast hsum_real
        _ = (fun y ↦ Finset.sum s (fun i ↦ |c i y|))ᵒ(x; d) := by
              exact coe_clarkeDirectionalDerivReal_of_locallyLipschitzAt
                (fun y ↦ Finset.sum s (fun i ↦ |c i y|)) x d hlocal_sum
    simpa [g, targetStrong, smul_eq_mul] using hsumE

end
