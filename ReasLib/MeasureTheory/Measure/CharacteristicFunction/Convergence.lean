/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Tactic.FunProp
import ReasLib.MeasureTheory.Measure.CharacteristicFunction
import ReasLib.Topology.UniformSpace.Ascoli
import ReasLib.Analysis.InnerProductSpace.ScalarCoordinate

/-!
# Characteristic functions and weak convergence

Weak convergence of probability measures on Euclidean space gives uniform
convergence of their characteristic functions on compact sets. Conversely, a
pointwise limit that is continuous at zero along each coordinate axis is the
characteristic function of a probability measure, and the original measures
converge weakly to it. Tightness follows by controlling the coordinate marginals.

The Cramér–Wold criterion gives existence of a weak limit exactly when every
one-dimensional projection has a weak limit.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open Filter MeasureTheory
open scoped Topology

variable {d : ℕ}

/-- A complex-valued function on `ℝ^d` is partially continuous at `0` if its restriction to each
coordinate axis is continuous at the origin. -/
@[expose] def PartiallyContinuousAtZero (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ i : Fin d, ContinuousAt (fun t : ℝ ↦ f (EuclideanSpace.single i t)) 0

-- Proof sketch: unfold `PartiallyContinuousAtZero`; one of its coordinate-axis continuity clauses
-- is exactly the desired statement.
/-- Partial continuity at `0` yields continuity along each coordinate axis through the origin. -/
theorem PartiallyContinuousAtZero.continuousAt_coordinate
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf : PartiallyContinuousAtZero f) (i : Fin d) :
    ContinuousAt (fun t : ℝ ↦ f (EuclideanSpace.single i t)) 0 :=
  hf i

namespace MeasureTheory

/-- The `i`th coordinate projection on `ℝ^d` is almost everywhere
measurable for every probability law. -/
private lemma coordinateAEMeasurable (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)
      (μ : Measure (EuclideanSpace ℝ (Fin d))) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).aemeasurable

/-- The `i`th coordinate marginal of a probability measure on `ℝ^d` is its pushforward by
coordinate evaluation at `i`. -/
noncomputable def ProbabilityMeasure.coordinateLaw
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (i : Fin d) : ProbabilityMeasure ℝ :=
  μ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)

/-- The characteristic function of the `i`th coordinate marginal is the
ambient characteristic function restricted to the `i`th coordinate axis. -/
lemma charFun_coordinateLaw_eq
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (i : Fin d) (u : ℝ) :
    charFun (μ.coordinateLaw i : Measure ℝ) u =
      charFun (μ : Measure (EuclideanSpace ℝ (Fin d))) (EuclideanSpace.single i u) := by
  -- Proof comment: normalize the left-hand side to the underlying `Measure.map`, then evaluate
  -- the ambient inner product against the inserted coordinate axis vector.
  change charFun (Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) μ.toMeasure) u = _
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply,
    MeasureTheory.integral_map (coordinateAEMeasurable μ i) (by fun_prop)]
  congr with x
  congr 1
  have hinner : inner ℝ x (EuclideanSpace.single i u) = u * x i := by
    simpa using (EuclideanSpace.inner_single_right (i := i) u x)
  simpa only [Complex.ofReal_mul] using congrArg (fun z : ℝ ↦ (z : ℂ) * Complex.I) hinner.symm

/-- The coordinate marginal of `μ` measures the coordinate tail event in
the same way as `μ` itself. -/
lemma measure_coordinateLaw_norm_gt_eq
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (i : Fin d) (r : ℝ) :
    (μ.coordinateLaw i : Measure ℝ) {x : ℝ | r < ‖x‖} =
      (μ : Measure (EuclideanSpace ℝ (Fin d))) {x : EuclideanSpace ℝ (Fin d) | r < ‖x i‖} := by
  -- Proof comment: apply the defining pushforward formula to the coordinate tail event.
  have htail : MeasurableSet {x : ℝ | r < ‖x‖} := by
    exact (isOpen_lt (continuous_const (y := r)) continuous_norm).measurableSet
  exact μ.map_apply' (coordinateAEMeasurable μ i) htail

/-- The coordinate marginal tail event matches the corresponding
basis-direction tail event in `ℝ^d`. -/
private lemma coordinateLaw_tail_eq_basisTail
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (i : Fin d) (r : ℝ) :
    (μ.coordinateLaw i : Measure ℝ) {x : ℝ | r < ‖x‖} =
      (μ : Measure (EuclideanSpace ℝ (Fin d)))
        {x : EuclideanSpace ℝ (Fin d) | r < ‖inner ℝ (EuclideanSpace.single i (1 : ℝ)) x‖} := by
  -- Proof comment: first rewrite the marginal tail by pushforward, then identify the basis inner
  -- product with the `i`th coordinate.
  rw [measure_coordinateLaw_norm_gt_eq]
  congr 1
  ext x
  have hcoord :
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) x = x i := by
    simpa using (EuclideanSpace.inner_single_left (i := i) (1 : ℝ) x)
  simp [hcoord]

/-- Coercing a sequence of probability measures to measures preserves its
range. -/
private lemma probabilityMeasure_image_range_eq
    (Ps : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    ProbabilityMeasure.toMeasure '' Set.range Ps =
      Set.range (fun n ↦ (Ps n : Measure (EuclideanSpace ℝ (Fin d)))) :=
  (Set.range_comp' _ _).symm

/-- Partial continuity of the pointwise characteristic-function limit
makes each coordinate marginal family tight. -/
private lemma coordinateLaw_isTightMeasureSet
    (Ps : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ charFun (Ps n) t) atTop (𝓝 (f t)))
    (hf : PartiallyContinuousAtZero f) (i : Fin d) :
    IsTightMeasureSet (Set.range fun n ↦ ((Ps n).coordinateLaw i : Measure ℝ)) := by
  -- Proof comment: the `i`th marginal characteristic functions converge to the coordinate-axis
  -- restriction of `f`, so the one-dimensional Lévy tightness theorem applies.
  refine isTightMeasureSet_of_tendsto_charFun (hf.continuousAt_coordinate i) ?_
  intro u
  simpa [charFun_coordinateLaw_eq] using hφ (EuclideanSpace.single i u)

/-- Tight coordinate marginals control the tails in the corresponding
orthonormal basis direction. -/
private lemma tendsto_basisFun_tail_of_coordinateLaw_isTight
    (Ps : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (i : Fin d)
    (hcoord_tight : IsTightMeasureSet (Set.range fun n ↦ ((Ps n).coordinateLaw i : Measure ℝ))) :
    Tendsto
      (fun r : ℝ ↦
        ⨆ μ ∈ Set.range fun n ↦ (Ps n : Measure (EuclideanSpace ℝ (Fin d))),
          μ {x : EuclideanSpace ℝ (Fin d) | r < ‖inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ) i) x‖})
      atTop (𝓝 0) := by
  have htail :
      Tendsto
        (fun r : ℝ ↦
          ⨆ ν ∈ Set.range fun n ↦ ((Ps n).coordinateLaw i : Measure ℝ),
            ν {x : ℝ | r < ‖x‖})
        atTop (𝓝 0) :=
    (isTightMeasureSet_iff_tendsto_measure_norm_gt
      (S := Set.range fun n ↦ ((Ps n).coordinateLaw i : Measure ℝ))).1 hcoord_tight
  have htailCoord :
      Tendsto
        (fun r : ℝ ↦
          ⨆ n, ((Ps n).coordinateLaw i : Measure ℝ) {x : ℝ | r < ‖x‖})
        atTop (𝓝 0) := by
    -- Proof comment: first rewrite the supremum over the range set as a supremum over indices.
    simpa only [iSup_range] using htail
  have htailSingle :
      Tendsto
        (fun r : ℝ ↦
          ⨆ n, (Ps n : Measure (EuclideanSpace ℝ (Fin d)))
            {x : EuclideanSpace ℝ (Fin d) | r < ‖inner ℝ (EuclideanSpace.single i (1 : ℝ)) x‖})
        atTop (𝓝 0) := by
    -- Proof comment: then transport the coordinate marginal tail back to the `single i 1`
    -- direction in `ℝ^d`.
    have hcoordToSingleEq :
        (fun r : ℝ ↦
          ⨆ n, ((Ps n).coordinateLaw i : Measure ℝ) {x : ℝ | r < ‖x‖}) =
          (fun r : ℝ ↦
            ⨆ n, (Ps n : Measure (EuclideanSpace ℝ (Fin d)))
              {x : EuclideanSpace ℝ (Fin d) |
                r < ‖inner ℝ (EuclideanSpace.single i (1 : ℝ)) x‖}) := by
      funext r
      exact iSup_congr fun n ↦ coordinateLaw_tail_eq_basisTail (μ := Ps n) (i := i) (r := r)
    rw [← hcoordToSingleEq]
    exact htailCoord
  have htailBasisFun :
      Tendsto
        (fun r : ℝ ↦
          ⨆ n, (Ps n : Measure (EuclideanSpace ℝ (Fin d)))
            {x : EuclideanSpace ℝ (Fin d) | r < ‖inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ) i) x‖})
        atTop (𝓝 0) := by
    -- Proof comment: finally rewrite `single i 1` into the orthonormal-basis spelling used by the
    -- tightness API.
    have hsingleToBasis :
        (fun r : ℝ ↦
          ⨆ n, (Ps n : Measure (EuclideanSpace ℝ (Fin d)))
            {x : EuclideanSpace ℝ (Fin d) | r < ‖inner ℝ (EuclideanSpace.single i (1 : ℝ)) x‖}) =
          (fun r : ℝ ↦
            ⨆ n, (Ps n : Measure (EuclideanSpace ℝ (Fin d)))
              {x : EuclideanSpace ℝ (Fin d) |
                r < ‖inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ) i) x‖}) := by
      funext r
      exact iSup_congr fun n ↦ by
        simp [EuclideanSpace.basisFun_apply]
    rw [← hsingleToBasis]
    exact htailSingle
  -- Proof comment: convert the indexed supremum back to the range-set form expected by the
  -- finite-dimensional tightness criterion.
  simpa only [iSup_range] using htailBasisFun

/-- A pointwise characteristic-function limit that is partially
continuous at `0` forces tightness of the full family on `ℝ^d`. -/
lemma isTightMeasureSet_range_of_partiallyContinuousAtZero
    (Ps : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ charFun (Ps n) t) atTop (𝓝 (f t)))
    (hf : PartiallyContinuousAtZero f) :
    IsTightMeasureSet (Set.range fun n ↦ (Ps n : Measure (EuclideanSpace ℝ (Fin d)))) := by
  -- Proof comment: tightness of each one-dimensional coordinate marginal upgrades to tightness in
  -- finite-dimensional Euclidean space by the basis-direction criterion.
  refine isTightMeasureSet_of_forall_basis_tendsto (b := EuclideanSpace.basisFun (Fin d) ℝ) ?_
  intro i
  exact tendsto_basisFun_tail_of_coordinateLaw_isTight Ps i
    (coordinateLaw_isTightMeasureSet Ps hφ hf i)

end MeasureTheory

-- Tightness gives uniform equicontinuity of the characteristic functions. Together with pointwise
-- convergence, this gives uniform convergence on each compact set.
/-- If probability measures on `ℝ^d` converge weakly to `P`, then their
characteristic functions converge to `charFun P` uniformly on every compact set. -/
theorem charFun_tendstoUniformlyOn_of_tendsto
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {Ps : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hP : Tendsto Ps atTop (𝓝 P)) :
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K →
      TendstoUniformlyOn (fun n t ↦ charFun (Ps n) t) (charFun P) atTop K := by
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℂ := fun n t ↦ charFun (Ps n) t
  have h_pointwise :
      ∀ t : EuclideanSpace ℝ (Fin d), Tendsto (fun n ↦ charFun (Ps n) t) atTop (𝓝 (charFun P t)) := by
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hP
  have h_charFunP_cont : ContinuousAt (charFun (P : Measure (EuclideanSpace ℝ (Fin d)))) 0 :=
    P.uniformContinuous_charFun.continuous.continuousAt
  have h_tight : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' Set.range Ps) := by
    rw [probabilityMeasure_image_range_eq]
    exact isTightMeasureSet_of_tendsto_charFun h_charFunP_cont h_pointwise
  have h_charFuns : charFun '' (ProbabilityMeasure.toMeasure '' Set.range Ps) = Set.range F := by
    ext φ
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      rcases hμ with ⟨ν, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(Ps n : Measure (EuclideanSpace ℝ (Fin d))), ⟨Ps n, ⟨n, rfl⟩, rfl⟩, rfl⟩
  have h_eqcont_set : (Set.range F).UniformEquicontinuous := by
    rw [← h_charFuns]
    exact
      uniformEquicontinuous_charFun_of_isTight (Set.range Ps) h_tight
  have h_eqcont : UniformEquicontinuous F :=
    uniformEquicontinuous_iff_range.2 h_eqcont_set
  intro K hK
  exact tendstoUniformlyOn_of_uniformEquicontinuous h_pointwise h_eqcont hK

-- Proof sketch: first use the coordinate-axis continuity assumption to apply the one-dimensional
-- tightness argument to each marginal and deduce tightness of the sequence on `ℝ^d`. Then extract
-- a weak limit by Prokhorov compactness, identify its characteristic function with `f` by
-- pointwise convergence and Lévy's characterization theorem, and conclude that the whole sequence
-- converges weakly to that probability measure.
/-- If the characteristic functions of `Ps n` converge pointwise to a function
`f` that is partially continuous at `0`, then `f` is the characteristic function of a probability
measure `Q` and `Ps` converges weakly to `Q`. -/
theorem exists_probabilityMeasure_of_tendsto_charFun
    (Ps : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hφ : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ charFun (Ps n) t) atTop (𝓝 (f t)))
    (hf : PartiallyContinuousAtZero f) :
    ∃ Q : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      (∀ t : EuclideanSpace ℝ (Fin d), charFun Q t = f t) ∧ Tendsto Ps atTop (𝓝 Q) := by
  -- Proof comment: use tightness to obtain a convergent subsequence, identify its limit by the
  -- common characteristic-function limit, and then invoke Lévy's convergence criterion.
  have h_tight : IsTightMeasureSet (ProbabilityMeasure.toMeasure '' Set.range Ps) := by
    rw [probabilityMeasure_image_range_eq]
    exact isTightMeasureSet_range_of_partiallyContinuousAtZero Ps hφ hf
  have hcomp : IsCompact (closure (Set.range Ps)) :=
    isCompact_closure_of_isTightMeasureSet (S := Set.range Ps) h_tight
  -- Proof comment: compact closure gives one convergent subsequence; its limit is forced by the
  -- common pointwise characteristic-function limit.
  obtain ⟨Q, _hQmem, φ, hφmono, hφtendsto⟩ :=
    hcomp.tendsto_subseq (fun n ↦ subset_closure ⟨n, rfl⟩)
  have hcharQ : ∀ t : EuclideanSpace ℝ (Fin d), charFun Q t = f t := by
    intro t
    have hQt :
        Tendsto (fun n ↦ charFun (Ps (φ n)) t) atTop (𝓝 (charFun Q t)) :=
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hφtendsto) t
    have hft : Tendsto (fun n ↦ charFun (Ps (φ n)) t) atTop (𝓝 (f t)) :=
      (hφ t).comp hφmono.tendsto_atTop
    exact tendsto_nhds_unique hQt hft
  refine ⟨Q, hcharQ, ?_⟩
  have hcharToQ : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ charFun (Ps n) t) atTop (𝓝 (charFun Q t)) := by
    -- Proof comment: the original pointwise limit becomes a limit to `charFun Q` after the
    -- subsequence identification step.
    intro t
    simpa [hcharQ t] using hφ t
  exact ProbabilityMeasure.tendsto_of_tendsto_charFun hcharToQ


namespace MeasureTheory

/-- The inner law of a probability measure `μ` on `ℝ^d` in direction `t` is its
one-dimensional pushforward along `x ↦ ⟪t, x⟫`. The scalar projection is almost everywhere
measurable for every such law. -/
@[expose] noncomputable def ProbabilityMeasure.innerLaw
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) : ProbabilityMeasure ℝ :=
  μ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ t x)

/-- Weak convergence of probability measures on `ℝ^d` is preserved under the scalar
projection in any fixed direction. -/
theorem ProbabilityMeasure.tendsto_innerLaw
    {μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : Tendsto μs atTop (𝓝 μ)) (t : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ (μs n).innerLaw t) atTop (𝓝 (μ.innerLaw t)) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ t x) := by
    fun_prop
  simpa only [ProbabilityMeasure.innerLaw] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μs μ hμ hcont

/-- The characteristic function of the inner law in direction `t`, at real frequency `u`,
equals the ambient characteristic function at `u • t`. -/
theorem charFun_innerLaw
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (t : EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    charFun (μ.innerLaw t : Measure ℝ) u =
      charFun (μ : Measure (EuclideanSpace ℝ (Fin d))) (u • t) := by
  rw [ProbabilityMeasure.innerLaw, ProbabilityMeasure.toMeasure_map]
  change charFun (μ.toMeasure.map (InnerProductSpace.toDualMap ℝ _ t)) u = _
  rw [charFun_map_eq_charFunDual_smul, charFun_eq_charFunDual_toDualMap]
  simp

/-- Weak convergence of every projected law yields pointwise convergence of
the multivariate characteristic functions. -/
private lemma tendsto_charFun_of_tendsto_innerLaws
    {μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → ProbabilityMeasure ℝ}
    (hν : ∀ t : EuclideanSpace ℝ (Fin d), Tendsto (fun n ↦ (μs n).innerLaw t) atTop (𝓝 (ν t))) :
    ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ charFun (μs n) t) atTop (𝓝 (charFun (ν t : Measure ℝ) (1 : ℝ))) := by
  intro t
  -- Proof comment: evaluate the one-dimensional characteristic functions at `u = 1`.
  have hchar :
      Tendsto (fun n ↦ charFun ((μs n).innerLaw t : Measure ℝ) (1 : ℝ)) atTop
        (𝓝 (charFun (ν t : Measure ℝ) (1 : ℝ))) :=
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (hν t)) (1 : ℝ)
  simpa [charFun_innerLaw] using hchar

/-- The axis restriction of the candidate limit agrees with the
characteristic function of the fixed axis law `ν (single i 1)`. -/
private lemma innerLawAxisLimit_eq_charFun
    {μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → ProbabilityMeasure ℝ}
    (hν : ∀ t : EuclideanSpace ℝ (Fin d), Tendsto (fun n ↦ (μs n).innerLaw t) atTop (𝓝 (ν t)))
    (i : Fin d) (s : ℝ) :
    charFun (ν (EuclideanSpace.single i s) : Measure ℝ) (1 : ℝ) =
      charFun (ν (EuclideanSpace.single i 1) : Measure ℝ) s := by
  -- Proof comment: compare the two limits of the same scalar sequence along the `i`th axis.
  have hleft :
      Tendsto (fun n ↦ charFun (μs n) (EuclideanSpace.single i s)) atTop
        (𝓝 (charFun (ν (EuclideanSpace.single i s) : Measure ℝ) (1 : ℝ))) :=
    tendsto_charFun_of_tendsto_innerLaws hν (EuclideanSpace.single i s)
  have hrightChar :
      Tendsto
        (fun n ↦ charFun ((μs n).innerLaw (EuclideanSpace.single i 1) : Measure ℝ) s)
        atTop
        (𝓝 (charFun (ν (EuclideanSpace.single i 1) : Measure ℝ) s)) :=
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (hν (EuclideanSpace.single i 1))) s
  have hright :
      Tendsto (fun n ↦ charFun (μs n) (EuclideanSpace.single i s)) atTop
        (𝓝 (charFun (ν (EuclideanSpace.single i 1) : Measure ℝ) s)) := by
    have hsingle : s • EuclideanSpace.single i (1 : ℝ) = EuclideanSpace.single i s := by
      ext j
      by_cases hij : j = i <;> simp [hij]
    simpa [charFun_innerLaw, hsingle] using hrightChar
  exact tendsto_nhds_unique hleft hright

/-- The frequency-one characteristic functions of the directional weak limits define a function
that is continuous at the origin along each coordinate axis. -/
private lemma innerLawLimit_partiallyContinuousAtZero
    {μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → ProbabilityMeasure ℝ}
    (hν : ∀ t : EuclideanSpace ℝ (Fin d), Tendsto (fun n ↦ (μs n).innerLaw t) atTop (𝓝 (ν t))) :
    PartiallyContinuousAtZero
      (fun t : EuclideanSpace ℝ (Fin d) ↦ charFun (ν t : Measure ℝ) (1 : ℝ)) := by
  intro i
  -- Proof comment: on each axis, the candidate limit is the characteristic function of one fixed
  -- one-dimensional probability law.
  have haxis :
      (fun s : ℝ ↦ charFun (ν (EuclideanSpace.single i s) : Measure ℝ) (1 : ℝ)) =
        fun s : ℝ ↦ charFun (ν (EuclideanSpace.single i 1) : Measure ℝ) s := by
    funext s
    exact innerLawAxisLimit_eq_charFun hν i s
  rw [haxis]
  exact
    (MeasureTheory.continuous_charFun
      (μ := (ν (EuclideanSpace.single i 1) : Measure ℝ))).continuousAt

/-- The Cramér–Wold device for weak convergence. A sequence of probability measures on `ℝ^d`
has a weak limit if and only if its scalar pushforwards along `x ↦ ⟪t, x⟫` have weak limits for
every direction `t`. -/
theorem ProbabilityMeasure.exists_tendsto_iff_forall_exists_tendsto_innerLaw
    (μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    (∃ μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)), Tendsto μs atTop (𝓝 μ)) ↔
      ∀ t : EuclideanSpace ℝ (Fin d), ∃ νt : ProbabilityMeasure ℝ,
        Tendsto (fun n ↦ (μs n).innerLaw t) atTop (𝓝 νt) := by
  constructor
  · rintro ⟨μ, hμ⟩ t
    exact ⟨μ.innerLaw t, ProbabilityMeasure.tendsto_innerLaw hμ t⟩
  · intro hproj
    choose ν hν using hproj
    -- The projected limits give pointwise convergence and continuity at zero on each axis.
    obtain ⟨Q, -, hQ⟩ := exists_probabilityMeasure_of_tendsto_charFun μs
      (tendsto_charFun_of_tendsto_innerLaws hν) (innerLawLimit_partiallyContinuousAtZero hν)
    exact ⟨Q, hQ⟩

/-- If `μs` converges weakly to `μ` and the projected laws converge weakly to `ν t` in
each direction `t`, then `ν t` is the pushforward of `μ` along `x ↦ ⟪t, x⟫`. -/
theorem ProbabilityMeasure.innerLaw_limit_eq_of_tendsto
    {μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → ProbabilityMeasure ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hν : ∀ t : EuclideanSpace ℝ (Fin d),
      Tendsto (fun n ↦ (μs n).innerLaw t) atTop (𝓝 (ν t))) :
    ∀ t : EuclideanSpace ℝ (Fin d), ν t = μ.innerLaw t := by
  intro t
  exact tendsto_nhds_unique (hν t) (ProbabilityMeasure.tendsto_innerLaw hμ t)

end MeasureTheory

namespace MeasureTheory.ProbabilityMeasure

/-- The embedding into the unique coordinate of one-dimensional Euclidean space is continuous. -/
private lemma continuous_single_zero :
    Continuous (EuclideanSpace.single (0 : Fin 1) : ℝ → EuclideanSpace ℝ (Fin 1)) := by
  have hsingle : Continuous fun t : ℝ ↦ (Pi.single (0 : Fin 1) t : Fin 1 → ℝ) := by
    refine _root_.continuous_pi ?_
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa only [Pi.single_eq_same] using (continuous_id' (X := ℝ))
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 1 ↦ ℝ)).comp hsingle

/-- Push a real probability law forward along the embedding into the unique coordinate. -/
private noncomputable def map_single_zero (ρ : ProbabilityMeasure ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  ρ.map (EuclideanSpace.single (0 : Fin 1))

/-- The characteristic function of the embedded law evaluates the original characteristic
function at the unique coordinate of the frequency. -/
private lemma charFun_map_single_zero (ρ : ProbabilityMeasure ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    charFun (map_single_zero ρ : Measure (EuclideanSpace ℝ (Fin 1))) x =
      charFun (ρ : Measure ℝ) (EuclideanSpace.Scalar.equiv x) := by
  rw [EuclideanSpace.Scalar.equiv_apply, map_single_zero, ProbabilityMeasure.toMeasure_map,
    MeasureTheory.charFun_apply, MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map continuous_single_zero.measurable.aemeasurable (by fun_prop)]
  congr with t
  congr 1
  have hinner : inner ℝ (EuclideanSpace.single (0 : Fin 1) t) x = x 0 * t := by
    simpa [mul_comm] using (EuclideanSpace.inner_single_left (i := (0 : Fin 1)) t x)
  simpa only [Complex.ofReal_mul] using congrArg (fun z : ℝ ↦ (z : ℂ) * Complex.I) hinner

/-- Weak convergence of real probability laws implies uniform convergence of their characteristic
functions on every compact set of real frequencies. -/
theorem charFun_tendstoUniformlyOn_of_tendsto_real
    {ρ : ProbabilityMeasure ℝ} {ρs : ℕ → ProbabilityMeasure ℝ}
    (hρ : Tendsto ρs atTop (𝓝 ρ)) :
    ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn (fun n t ↦ charFun (ρs n) t) (charFun ρ) atTop K := by
  intro K hK
  have hpush : Tendsto (fun n ↦ map_single_zero (ρs n)) atTop (𝓝 (map_single_zero ρ)) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ρs ρ hρ continuous_single_zero
  have huni := _root_.charFun_tendstoUniformlyOn_of_tendsto hpush _
    (hK.image continuous_single_zero)
  rw [Metric.tendstoUniformlyOn_iff] at huni ⊢
  intro ε hε
  filter_upwards [huni ε hε] with n hn t ht
  have hcoord : EuclideanSpace.Scalar.equiv (EuclideanSpace.single (0 : Fin 1) t) = t := by
    rw [EuclideanSpace.Scalar.equiv_apply, PiLp.single_apply]
    simp
  simpa only [charFun_map_single_zero, hcoord] using hn _ ⟨t, ht, rfl⟩

end MeasureTheory.ProbabilityMeasure
