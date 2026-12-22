/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.ClosedCube
public import ReasLib.Probability.Process.Modification
public import ReasLib.Topology.MetricSpace.Holder
public import Mathlib.Probability.Process.Kolmogorov
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import ReasLib.MeasureTheory.Integral.Markov
import ReasLib.Probability.Process.Kolmogorov
import ReasLib.Probability.Process.DyadicIncrements
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.Bases
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Kolmogorov continuity for Euclidean parameters

For a process indexed by `ℝ^d`, the cube condition bounds the moment of order
`α` of each increment by a constant times the time-parameter distance raised
to `d + β`. For a process on a probability space with values in a complete
second-countable metric space, the bound gives a modification on the cube
whose paths are Hölder of every prescribed order `0 < γ < β / α`.
If the bound holds on every positive-radius centered cube, with constants
allowed to depend on the cube, the cube modifications yield a locally
`γ`-Hölder modification on all of `ℝ^d`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
variable {d : ℕ}

/-- A process has locally Hölder sample paths of exponent `γ` if every sample path is locally
Hölder of order `γ` on the Euclidean parameter space. -/
@[expose] def HasLocallyHolderPaths (γ : ℝ≥0) (Y : EuclideanSpace ℝ (Fin d) → Ω → E) : Prop :=
  ∀ ω : Ω, LocallyHolderWith γ (fun t ↦ Y t ω)

/-- The restriction of `X` to `[-T, T]^d` is a Kolmogorov process with increment moment
exponent `α`, distance exponent `d + β`, and constant `C`. The condition includes
measurability of the paired process at every two indices. -/
@[expose] def IsKolmogorovProcessOnEuclideanClosedCube
    (μ : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    (T α β C : ℝ≥0) : Prop :=
  IsKolmogorovProcess (fun t : euclideanClosedCube d (T : ℝ) ↦ X t) μ (α : ℝ)
    (((d : ℝ≥0) + β : ℝ)) C

/-- The Kolmogorov bound on the cube subtype gives the increment estimate for ambient points
in the cube. -/
theorem IsKolmogorovProcessOnEuclideanClosedCube.increment_lintegral_le
    {μ : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → E}
    {T α β C : ℝ≥0}
    (h : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C)
    {s t : EuclideanSpace ℝ (Fin d)}
    (hs : s ∈ euclideanClosedCube d (T : ℝ))
    (ht : t ∈ euclideanClosedCube d (T : ℝ)) :
    ∫⁻ ω, edist (X t ω) (X s ω) ^ (α : ℝ) ∂μ ≤
      (C : ℝ≥0∞) * edist t s ^ (((d : ℝ≥0) + β : ℝ)) := by
  -- Proof comment: the owner hypothesis already lives on the cube subtype, so the ambient-point
  -- statement is just the subtype estimate with coercions simplified away.
  simpa [edist_comm] using h.kolmogorovCondition ⟨s, hs⟩ ⟨t, ht⟩

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- If a process admits a Kolmogorov bound with exponents `α` and `d + β` on each
positive-radius centered cube, then on each such cube the `α`-increment moment is bounded by
a radius-dependent constant times the `(d + β)`-power of the Euclidean distance. -/
theorem momentBound_of_cubeKolmogorov
    (μ : Measure Ω)
    {d : ℕ} {α β : ℝ≥0}
    {X : EuclideanSpace ℝ (Fin d) → Ω → E}
    (hX :
      ∀ T : ℝ≥0, 0 < T → ∃ C : ℝ≥0, IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C) :
    ∀ T : ℝ, 0 < T →
      ∃ C : ℝ≥0, ∀ s t : EuclideanSpace ℝ (Fin d),
        (∀ i : Fin d, |s i| ≤ T) →
        (∀ i : Fin d, |t i| ≤ T) →
          ∫⁻ ω, edist (X t ω) (X s ω) ^ (α : ℝ) ∂μ ≤
            (C : ℝ≥0∞) * (ENNReal.ofReal ‖t - s‖) ^ (((d : ℝ≥0) + β : ℝ)) := by
  intro T hT
  rcases hX (Real.toNNReal T) (Real.toNNReal_pos.mpr hT) with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  intro s t hs ht
  have hsCube : s ∈ euclideanClosedCube d (Real.toNNReal T : ℝ) := by
    -- Proof comment: the coordinatewise absolute-value bound is exactly the closed-cube
    -- membership predicate.
    simpa [mem_euclideanClosedCube_iff, Set.mem_Icc, abs_le, Real.toNNReal_of_nonneg hT.le] using hs
  have htCube : t ∈ euclideanClosedCube d (Real.toNNReal T : ℝ) := by
    -- Proof comment: the same coordinatewise rewriting identifies `t` with a cube point.
    simpa [mem_euclideanClosedCube_iff, Set.mem_Icc, abs_le, Real.toNNReal_of_nonneg hT.le] using ht
  simpa only [Subtype.edist_mk_mk, Subtype.dist_eq, edist_dist, dist_eq_norm] using
    hC.kolmogorovCondition ⟨t, htCube⟩ ⟨s, hsCube⟩

/-- The `n`-th cube in the Euclidean exhaustion has radius `n + 1`. -/
private def closedCubeRadius (n : ℕ) : ℝ≥0 :=
  n + 1

/-- Every nested closed-cube radius is positive. -/
private lemma closedCubeRadius_pos (n : ℕ) : 0 < closedCubeRadius n := by
  simp [closedCubeRadius]

/-- The `n`-th nested closed cube is `[-(n+1), n+1]^d`. -/
private abbrev nestedClosedCube (d : ℕ) (n : ℕ) :=
  euclideanClosedCube d ((closedCubeRadius n : ℝ))

/-- The nested cube radii are monotone. -/
private lemma closedCubeRadius_mono {m n : ℕ} (hmn : m ≤ n) :
    ((closedCubeRadius m : ℝ≥0) : ℝ) ≤ (closedCubeRadius n : ℝ) := by
  norm_num [closedCubeRadius]
  exact_mod_cast hmn

/-- Inclusion of nested closed cubes is given by the identity on the
ambient Euclidean space. -/
private def closedCubeInclusion {m n : ℕ} (hmn : m ≤ n) :
    nestedClosedCube d m → nestedClosedCube d n :=
  fun x ↦ ⟨x.1, euclideanClosedCube_mono (d := d) (closedCubeRadius_mono hmn) x.2⟩

/-- Composing two nested closed-cube inclusions gives the direct inclusion. -/
private lemma closedCubeInclusion_comp {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k)
    (x : nestedClosedCube d m) :
    closedCubeInclusion (d := d) hnk (closedCubeInclusion (d := d) hmn x) =
      closedCubeInclusion (d := d) (le_trans hmn hnk) x := by
  rfl

/-- Every point lies in the nested cube indexed by the ceiling of its
norm. -/
private lemma self_mem_nestedClosedCube (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ nestedClosedCube d (Nat.ceil ‖x‖) := by
  apply mem_euclideanClosedCube_iff.mpr
  intro i
  have hcoord : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  have hradius : ‖x‖ ≤ (closedCubeRadius (Nat.ceil ‖x‖) : ℝ) := by
    have hceil : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
    norm_num [closedCubeRadius]
    linarith
  simpa [Set.mem_Icc] using abs_le.mp (le_trans hcoord hradius)

/-- The closed cube of radius `n + 1` is nonempty. -/
private lemma nonempty_nestedClosedCube (n : ℕ) :
    Nonempty (nestedClosedCube d n) :=
  ⟨⟨0, zero_mem_euclideanClosedCube (d := d) <| by
      positivity⟩⟩

/-- Fix a dense sequence on each nested closed cube. -/
private noncomputable def closedCubeDensePoint (n : ℕ) :
    ℕ → nestedClosedCube d n :=
  @TopologicalSpace.denseSeq (nestedClosedCube d n) inferInstance inferInstance
    (nonempty_nestedClosedCube (d := d) n)

/-- The chosen dense sequence is indeed dense in the corresponding
nested closed cube. -/
private lemma denseRange_closedCubeDensePoint (n : ℕ) :
    DenseRange (closedCubeDensePoint (d := d) n) :=
  @TopologicalSpace.denseRange_denseSeq (nestedClosedCube d n) inferInstance inferInstance
    (nonempty_nestedClosedCube (d := d) n)

/-- A point in the unit ball around `x` lies in the next larger
nested closed cube centered at the origin. -/
private lemma mem_nestedClosedCube_of_mem_ball {x t : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Metric.ball x 1) :
    t ∈ nestedClosedCube d (Nat.ceil ‖x‖ + 1) := by
  have hdist : dist t x < 1 := Metric.mem_ball.1 ht
  have hnorm : ‖t‖ ≤ ‖x‖ + 1 := by
    have hlt :
        ‖t‖ < ‖x‖ + 1 := by
      calc
        ‖t‖ = ‖(t - x) + x‖ := by abel_nf
        _ ≤ ‖t - x‖ + ‖x‖ := norm_add_le _ _
        _ < 1 + ‖x‖ := by
              gcongr
              simpa [dist_eq_norm] using hdist
        _ = ‖x‖ + 1 := by ring
    exact le_of_lt hlt
  apply mem_euclideanClosedCube_iff.mpr
  intro i
  have hcoord : |t i| ≤ ‖t‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le t i
  have hradius : ‖x‖ + 1 ≤ (closedCubeRadius (Nat.ceil ‖x‖ + 1) : ℝ) := by
    have hceil : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
    norm_num [closedCubeRadius]
    linarith
  simpa [Set.mem_Icc] using abs_le.mp (le_trans hcoord <| le_trans hnorm hradius)

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- On a nested cube, agreement on the chosen dense sequence upgrades
to agreement everywhere once both paths are Hölder. -/
private lemma eqOn_nestedClosedCube_of_denseEq
    {n : ℕ}
    {f : nestedClosedCube d n → E}
    {g : nestedClosedCube d (n + 1) → E}
    {Kf Kg : ℝ≥0}
    (hγ₀ : 0 < γ)
    (hf : HolderWith Kf γ f)
    (hg : HolderWith Kg γ g)
    (hDenseEq :
      ∀ k : ℕ,
        f (closedCubeDensePoint (d := d) n k) =
          g (closedCubeInclusion (d := d) (Nat.le_succ n)
            (closedCubeDensePoint (d := d) n k))) :
    ∀ t : nestedClosedCube d n,
      f t = g (closedCubeInclusion (d := d) (Nat.le_succ n) t) := by
  let gSmall : nestedClosedCube d n → E :=
    fun t ↦ g (closedCubeInclusion (d := d) (Nat.le_succ n) t)
  have hgSmall : HolderWith Kg γ gSmall := by
    -- Proof comment: the nested-cube inclusion is the identity on the ambient Euclidean space, so
    -- the Hölder estimate restricts verbatim to the smaller cube.
    intro s t
    exact hg (closedCubeInclusion (d := d) (Nat.le_succ n) s)
        (closedCubeInclusion (d := d) (Nat.le_succ n) t)
  let seq : ℕ → nestedClosedCube d n := closedCubeDensePoint (d := d) n
  have hseqDense : Dense (Set.range seq) := by
    simpa [DenseRange, seq] using denseRange_closedCubeDensePoint (d := d) n
  have hEqOn : Set.EqOn f gSmall (Set.range seq) := by
    intro t ht
    rcases ht with ⟨k, rfl⟩
    simpa [seq, gSmall] using hDenseEq k
  -- Proof comment: Hölder paths are continuous, so equality on a dense set forces equality on
  -- the whole compact cube.
  have hfun : f = gSmall :=
    Continuous.ext_on hseqDense (hf.continuous hγ₀) (hgSmall.continuous hγ₀) hEqOn
  intro t
  exact congrFun hfun t

omit [MeasurableSpace Ω] [CompleteSpace E] [SecondCountableTopology E] in
/-- On the full-measure good branch where adjacent nested-cube
versions agree on dense sequences, all nested-cube versions are compatible on overlaps. -/
private lemma nestedCubeVersion_eq_of_good
    (Y : ∀ n : ℕ, nestedClosedCube d n → Ω → E)
    (hHolder :
      ∀ n : ℕ, ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderWith K γ (fun t : nestedClosedCube d n ↦ Y n t ω))
    (hγ₀ : 0 < γ)
    {ω : Ω}
    (hGood :
      ∀ n k,
        Y n (closedCubeDensePoint (d := d) n k) ω =
          Y (n + 1)
            (closedCubeInclusion (d := d) (Nat.le_succ n)
              (closedCubeDensePoint (d := d) n k)) ω) :
    ∀ {m n : ℕ} (hmn : m ≤ n) (t : nestedClosedCube d m),
      Y m t ω = Y n (closedCubeInclusion (d := d) hmn t) ω := by
  intro m n hmn
  induction hmn with
  | refl =>
      intro t
      rfl
  | @step n hmn ih =>
      intro t
      rcases hHolder n ω with ⟨Kn, hKn⟩
      rcases hHolder (n + 1) ω with ⟨Kn1, hKn1⟩
      have hadj :
          ∀ s : nestedClosedCube d n,
            Y n s ω =
              Y (n + 1) (closedCubeInclusion (d := d) (Nat.le_succ n) s) ω :=
        eqOn_nestedClosedCube_of_denseEq
          (d := d)
          (γ := γ)
          (hγ₀ := hγ₀)
          (f := fun s ↦ Y n s ω)
          (g := fun s ↦ Y (n + 1) s ω)
          hKn
          hKn1
          (hDenseEq := hGood n)
      calc
        Y m t ω = Y n (closedCubeInclusion (d := d) hmn t) ω := ih t
        _ = Y (n + 1)
              (closedCubeInclusion (d := d) (Nat.le_succ n)
                (closedCubeInclusion (d := d) hmn t)) ω := hadj _
        _ = Y (n + 1)
              (closedCubeInclusion (d := d) (le_trans hmn (Nat.le_succ n)) t) ω := by
              rw [closedCubeInclusion_comp]

/-- The clipped ambient process agrees with the original process on
the cube. -/
private noncomputable def clippedCubeProcess
    (T : ℝ≥0)
    (X : EuclideanSpace ℝ (Fin d) → Ω → E) :
    EuclideanSpace ℝ (Fin d) → Ω → E :=
  fun x ω ↦ X (clipToEuclideanClosedCube (d := d) T x).1 ω

omit [MeasurableSpace Ω] [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E] in
/-- On cube points, the clipped ambient process is literally `X`. -/
private lemma clippedCubeProcess_eq_on_closedCube
    (T : ℝ≥0)
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ euclideanClosedCube d (T : ℝ)) :
    clippedCubeProcess (d := d) T X x = X x := by
  -- Proof comment: once `x` already belongs to the cube, the clipping map is the identity.
  funext ω
  simp [clippedCubeProcess, clipToEuclideanClosedCube_eq_self (d := d) hx]

/-- Clipping the ambient process into one fixed cube preserves the
Kolmogorov condition with the same exponents and constant on every larger cube. -/
private theorem isKolmogorovProcessOnEuclideanClosedCube_clippedCubeProcess
    (μ : Measure Ω)
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {α β T C : ℝ≥0}
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C)
    (R : ℝ≥0) :
    IsKolmogorovProcessOnEuclideanClosedCube μ (clippedCubeProcess (d := d) T X) R α β C := by
  refine
    { measurablePair := ?_
      kolmogorovCondition := ?_
      p_pos := hC.p_pos
      q_pos := hC.q_pos }
  · intro s t
    -- Proof comment: every clipped point lands back in the original cube, so the pair
    -- measurability is read directly from the original cube owner.
    simpa [clippedCubeProcess] using
      hC.measurablePair
        (clipToEuclideanClosedCube (d := d) T s.1)
        (clipToEuclideanClosedCube (d := d) T t.1)
  · intro s t
    have hclip :
        edist
            (((clipToEuclideanClosedCube (d := d) T s.1 : euclideanClosedCube d (T : ℝ)) :
                EuclideanSpace ℝ (Fin d)))
            (((clipToEuclideanClosedCube (d := d) T t.1 : euclideanClosedCube d (T : ℝ)) :
                EuclideanSpace ℝ (Fin d))) ≤ edist s t := by
      exact edist_clipToEuclideanClosedCube_le (d := d) T s.1 t.1
    have hclip_pow :
        edist
            (((clipToEuclideanClosedCube (d := d) T s.1 : euclideanClosedCube d (T : ℝ)) :
                EuclideanSpace ℝ (Fin d)))
            (((clipToEuclideanClosedCube (d := d) T t.1 : euclideanClosedCube d (T : ℝ)) :
                EuclideanSpace ℝ (Fin d))) ^
          (((d : ℝ≥0) : ℝ) + β) ≤
          edist s t ^ (((d : ℝ≥0) : ℝ) + β) :=
      ENNReal.rpow_le_rpow hclip (by positivity)
    -- Proof comment: the original increment bound is applied at the clipped endpoints, and the
    -- contraction of the clipping map transports the right-hand side back to the larger cube.
    calc
      ∫⁻ ω,
          edist
              ((clippedCubeProcess (d := d) T X) s ω)
              ((clippedCubeProcess (d := d) T X) t ω) ^ (α : ℝ) ∂μ
          ≤
            (C : ℝ≥0∞) *
              edist
                (((clipToEuclideanClosedCube (d := d) T s.1 :
                    euclideanClosedCube d (T : ℝ)) :
                    EuclideanSpace ℝ (Fin d)))
                (((clipToEuclideanClosedCube (d := d) T t.1 :
                    euclideanClosedCube d (T : ℝ)) :
                    EuclideanSpace ℝ (Fin d))) ^ (((d : ℝ≥0) : ℝ) + β) := by
              simpa [clippedCubeProcess] using
                IsKolmogorovProcessOnEuclideanClosedCube.increment_lintegral_le
                  (d := d)
                  (μ := μ)
                  (X := X)
                  (T := T)
                  (α := α)
                  (β := β)
                  (C := C)
                  hC
                  (s := ((clipToEuclideanClosedCube (d := d) T t.1 :
                    euclideanClosedCube d (T : ℝ)) : EuclideanSpace ℝ (Fin d)))
                  (t := ((clipToEuclideanClosedCube (d := d) T s.1 :
                    euclideanClosedCube d (T : ℝ)) : EuclideanSpace ℝ (Fin d)))
                  (clipToEuclideanClosedCube T t.1).2
                  (clipToEuclideanClosedCube T s.1).2
      _ ≤ (C : ℝ≥0∞) * edist s t ^ (((d : ℝ≥0) : ℝ) + β) := by
            gcongr

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Restricting an ambient locally Hölder map to the closed-cube
subtype preserves local Hölder control. -/
private lemma locallyHolderWith_restrict_euclideanClosedCube
    {T γ : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → E}
    (hf : LocallyHolderWith γ f) :
    LocallyHolderWith γ (fun t : euclideanClosedCube d (T : ℝ) ↦ f t.1) := by
  intro t
  rcases hf t.1 with ⟨s, hs, C, hC⟩
  -- Proof comment: pull the ambient neighborhood back along the subtype inclusion and reuse the
  -- same Hölder estimate on the restricted set.
  refine ⟨Subtype.val ⁻¹' s, ?_, C, ?_⟩
  · exact continuous_subtype_val.continuousAt.preimage_mem_nhds hs
  · intro u hu v hv
    exact hC u.1 hu v.1 hv

omit [MeasurableSpace Ω] [CompleteSpace E] [SecondCountableTopology E] in
/-- Ambient locally Hölder sample paths restrict to locally Hölder
sample paths on every closed cube. -/
private lemma hasLocallyHolderPaths_restrict_euclideanClosedCube
    {T γ : ℝ≥0}
    {Y : EuclideanSpace ℝ (Fin d) → Ω → E}
    (hY : HasLocallyHolderPaths (d := d) γ Y) :
    ∀ ω : Ω,
      LocallyHolderWith γ
        (fun t : euclideanClosedCube d (T : ℝ) ↦ Y t.1 ω) := by
  intro ω
  exact
    locallyHolderWith_restrict_euclideanClosedCube
      (d := d)
      (T := T)
      (γ := γ)
      (f := fun x ↦ Y x ω)
      (hY ω)

/-- A row-`n` coordinate fiber freezes every coordinate except `i`
at translated dyadic anchor points from `[0, 2T]`, including the terminal anchor `2T`. -/
private abbrev cubeFiberAnchor (T : ℝ≥0) (n : ℕ) (i : Fin d) :=
  {j : Fin d // j ≠ i} → Fin (TimePartition.dyadicCutoff (2 * T) n + 1)

/-- The fixed anchor vector for a row-`n` coordinate fiber uses `0`
in the varying coordinate and translated dyadic anchor values elsewhere. -/
private noncomputable def cubeFiberBase
    (T : ℝ≥0) (n : ℕ) (i : Fin d) (a : cubeFiberAnchor (d := d) T n i) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d =>
    if h : j = i then
      0
    else
      ((TimePartition.clippedDyadicPoint (2 * T) n (a ⟨j, h⟩) : NNReal) : ℝ) - T

/-- A coordinate fiber point is obtained from the anchor vector by
varying only the `i`-th coordinate through the translated interval `[0, 2T] - T = [-T, T]`. -/
private noncomputable def cubeFiberPoint
    (T : ℝ≥0) (n : ℕ) (i : Fin d) (a : cubeFiberAnchor (d := d) T n i) (u : NNReal) :
    euclideanClosedCube d (T : ℝ) :=
  ⟨cubeFiberBase (d := d) T n i a +
      EuclideanSpace.single i (((min (2 * T) u : NNReal) : ℝ) - T), by
    apply mem_euclideanClosedCube_iff.mpr
    intro j
    by_cases hj : j = i
    · subst hj
      have hcoord :
          (cubeFiberBase (d := d) T n j a +
              EuclideanSpace.single j (((min (2 * T) u : NNReal) : ℝ) - T)) j =
            (((min (2 * T) u : NNReal) : ℝ) - T) := by
        simp [cubeFiberBase]
      have hmin_nonneg : (0 : ℝ) ≤ ((min (2 * T) u : NNReal) : ℝ) := by
        positivity
      have hmin_le : ((min (2 * T) u : NNReal) : ℝ) ≤ (2 : ℝ) * T := by
        exact_mod_cast min_le_left (2 * T) u
      -- Proof comment: the varying coordinate is clipped to `[0, 2T]`, so translating by `-T`
      -- lands exactly in `[-T, T]`.
      rw [hcoord]
      constructor <;> linarith
    · have hanchor :
          TimePartition.clippedDyadicPoint (2 * T) n (a ⟨j, hj⟩) ∈ Set.Icc (0 : NNReal) (2 * T) :=
        TimePartition.clippedDyadicPoint_mem_Icc (2 * T) n (a ⟨j, hj⟩)
      have hcoord :
          (cubeFiberBase (d := d) T n i a +
              EuclideanSpace.single i (((min (2 * T) u : NNReal) : ℝ) - T)) j =
            ((TimePartition.clippedDyadicPoint (2 * T) n (a ⟨j, hj⟩) : NNReal) : ℝ) - T := by
        simp [cubeFiberBase, hj]
      have hanchor_nonneg : (0 : ℝ) ≤
          ((TimePartition.clippedDyadicPoint (2 * T) n (a ⟨j, hj⟩) : NNReal) : ℝ) := by
        exact_mod_cast hanchor.1
      have hanchor_le : ((TimePartition.clippedDyadicPoint (2 * T) n (a ⟨j, hj⟩) : NNReal) : ℝ) ≤
          (2 : ℝ) * T := by
        exact_mod_cast hanchor.2
      -- Proof comment: the frozen anchor coordinates come from the same translated interval
      -- `[0, 2T]`, so the same shift argument places them in `[-T, T]`.
      rw [hcoord]
      constructor <;> linarith⟩

/-- The anchor vector contributes `0` in the varying coordinate. -/
private lemma cubeFiberBase_apply_same
    (T : ℝ≥0) (n : ℕ) (i : Fin d) (a : cubeFiberAnchor (d := d) T n i) :
    cubeFiberBase (d := d) T n i a i = 0 := by
  simp [cubeFiberBase]

/-- Away from the varying coordinate, the fiber base records the
translated dyadic anchor values. -/
private lemma cubeFiberBase_apply_ne
    (T : ℝ≥0) (n : ℕ) (i j : Fin d) (a : cubeFiberAnchor (d := d) T n i) (hj : j ≠ i) :
    cubeFiberBase (d := d) T n i a j =
      ((TimePartition.clippedDyadicPoint (2 * T) n (a ⟨j, hj⟩) : NNReal) : ℝ) - T := by
  simp [cubeFiberBase, hj]

/-- On the varying coordinate, a fiber point is just the translated
clipped interval parameter. -/
private lemma cubeFiberPoint_apply_same
    (T : ℝ≥0) (n : ℕ) (i : Fin d) (a : cubeFiberAnchor (d := d) T n i) (u : NNReal) :
    (cubeFiberPoint (d := d) T n i a u : EuclideanSpace ℝ (Fin d)) i =
      (((min (2 * T) u : NNReal) : ℝ) - T) := by
  simp [cubeFiberPoint, cubeFiberBase]

/-- Away from the varying coordinate, a fiber point keeps the fixed
translated dyadic anchor value. -/
private lemma cubeFiberPoint_apply_ne
    (T : ℝ≥0) (n : ℕ) (i j : Fin d) (a : cubeFiberAnchor (d := d) T n i) (u : NNReal)
    (hj : j ≠ i) :
    (cubeFiberPoint (d := d) T n i a u : EuclideanSpace ℝ (Fin d)) j =
      ((TimePartition.clippedDyadicPoint (2 * T) n (a ⟨j, hj⟩) : NNReal) : ℝ) - T := by
  simp [cubeFiberPoint, cubeFiberBase, hj]

/-- On the true interval `[0, 2T]`, the fiber point is a translated
single-coordinate perturbation of the fixed anchor vector. -/
private lemma cubeFiberPoint_eq_base_add_single
    (T : ℝ≥0) (n : ℕ) (i : Fin d) (a : cubeFiberAnchor (d := d) T n i)
    (u : Set.Icc (0 : NNReal) (2 * T)) :
    ((cubeFiberPoint (d := d) T n i a u.1 : euclideanClosedCube d (T : ℝ)) :
        EuclideanSpace ℝ (Fin d)) =
      cubeFiberBase (d := d) T n i a + EuclideanSpace.single i (((u : NNReal) : ℝ) - T) := by
  ext j
  by_cases hj : j = i
  · subst hj
    have hu : min (2 * T) (u : NNReal) = (u : NNReal) := min_eq_right u.2.2
    simp [cubeFiberPoint, cubeFiberBase, hu]
  · have hu : min (2 * T) (u : NNReal) = (u : NNReal) := min_eq_right u.2.2
    simp [cubeFiberPoint, cubeFiberBase, hj, hu]

/-- Along one coordinate fiber, the ambient Euclidean distance is
exactly the interval distance in the varying parameter. -/
private lemma dist_cubeFiberPoint_eq
    (T : ℝ≥0) (n : ℕ) (i : Fin d) (a : cubeFiberAnchor (d := d) T n i)
    (s t : Set.Icc (0 : NNReal) (2 * T)) :
    dist
        (((cubeFiberPoint (d := d) T n i a s.1 : euclideanClosedCube d (T : ℝ)) :
            EuclideanSpace ℝ (Fin d)))
        (((cubeFiberPoint (d := d) T n i a t.1 : euclideanClosedCube d (T : ℝ)) :
            EuclideanSpace ℝ (Fin d))) =
      dist s t := by
  -- Proof comment: translating by the fixed anchor vector does not change distance, and only one
  -- Euclidean coordinate varies along the fiber.
  calc
    dist
        (((cubeFiberPoint (d := d) T n i a s.1 : euclideanClosedCube d (T : ℝ)) :
            EuclideanSpace ℝ (Fin d)))
        (((cubeFiberPoint (d := d) T n i a t.1 : euclideanClosedCube d (T : ℝ)) :
            EuclideanSpace ℝ (Fin d))) =
      dist
        (EuclideanSpace.single i (((s : NNReal) : ℝ) - T))
        (EuclideanSpace.single i (((t : NNReal) : ℝ) - T)) := by
          rw [cubeFiberPoint_eq_base_add_single (d := d) T n i a s,
            cubeFiberPoint_eq_base_add_single (d := d) T n i a t, dist_add_left]
    _ = dist (((s : NNReal) : ℝ) - T) (((t : NNReal) : ℝ) - T) := by
          simp
    _ = dist ((s : NNReal) : ℝ) ((t : NNReal) : ℝ) := by
          simp [sub_eq_add_neg]
    _ = dist s t := by
          rfl

/-- Extended distance along a coordinate fiber agrees with extended distance between its
interval parameters. -/
private lemma edist_cubeFiberPoint_eq
    (T : ℝ≥0) (n : ℕ) (i : Fin d) (a : cubeFiberAnchor (d := d) T n i)
    (s t : Set.Icc (0 : NNReal) (2 * T)) :
    edist
        (((cubeFiberPoint (d := d) T n i a s.1 : euclideanClosedCube d (T : ℝ)) :
            EuclideanSpace ℝ (Fin d)))
        (((cubeFiberPoint (d := d) T n i a t.1 : euclideanClosedCube d (T : ℝ)) :
            EuclideanSpace ℝ (Fin d))) =
      edist s t := by
  simpa [edist_dist] using congrArg ENNReal.ofReal (dist_cubeFiberPoint_eq (d := d) T n i a s t)

/-- The interval exponent on one coordinate fiber is
`1 + ((d - 1) + β) = d + β`. -/
private lemma cubeFiberExponent_eq
    (i : Fin d) {β : ℝ≥0} :
    (((d : ℝ≥0) + β : ℝ≥0) : ℝ) =
      1 + ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ≥0) : ℝ) := by
  have hd : 0 < d := Fin.pos i
  have hd' : d = (d - 1) + 1 := by
    simpa [Nat.succ_eq_add_one] using (Nat.succ_pred_eq_of_pos hd).symm
  have hcast : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hd'
  change (d : ℝ) + (β : ℝ) = 1 + (((d - 1 : ℕ) : ℝ) + (β : ℝ))
  rw [hcast]
  ring

/-- A translated coordinate fiber of the cube hypothesis satisfies the
one-dimensional Kolmogorov condition with exponent parameter `(d - 1) + β`. -/
private theorem cubeFiberProcess_isKolmogorovProcessOnIcc
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {α β T C : ℝ≥0}
    (hβ : 0 < β)
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C)
    (n : ℕ) (i : Fin d) (a : cubeFiberAnchor (d := d) T n i) :
    IsKolmogorovProcessOnIcc μ
      (fun u ω ↦ X (cubeFiberPoint (d := d) T n i a u).1 ω)
      (2 * T) α (((d - 1 : ℕ) : ℝ≥0) + β) C := by
  refine ⟨hC.p_pos, add_pos_of_nonneg_of_pos (by positivity) hβ, ?_⟩
  refine
    { measurablePair := ?_
      kolmogorovCondition := ?_
      p_pos := hC.p_pos
      q_pos := by positivity }
  · intro s t
    -- Proof comment: on each fixed fiber, measurability is inherited by evaluating the cube hypothesis
    -- at two fixed cube points.
    simpa using
      hC.measurablePair
        (cubeFiberPoint (d := d) T n i a s.1)
        (cubeFiberPoint (d := d) T n i a t.1)
  · intro s t
    -- Proof comment: the cube hypothesis controls the two fiber points, and the fiber geometry reduces
    -- the ambient distance back to the interval distance in the varying coordinate.
    change
      ∫⁻ ω, edist (X (cubeFiberPoint (d := d) T n i a s.1).1 ω)
            (X (cubeFiberPoint (d := d) T n i a t.1).1 ω) ^ (α : ℝ) ∂μ ≤
        (C : ℝ≥0∞) * edist s t ^ (1 + ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)))
    calc
      ∫⁻ ω, edist (X (cubeFiberPoint (d := d) T n i a s.1).1 ω)
            (X (cubeFiberPoint (d := d) T n i a t.1).1 ω) ^ (α : ℝ) ∂μ
          ≤
            (C : ℝ≥0∞) *
              edist
                (((cubeFiberPoint (d := d) T n i a s.1 : euclideanClosedCube d (T : ℝ)) :
                    EuclideanSpace ℝ (Fin d)))
                (((cubeFiberPoint (d := d) T n i a t.1 : euclideanClosedCube d (T : ℝ)) :
                    EuclideanSpace ℝ (Fin d))) ^
                (((d : ℝ≥0) + β : ℝ)) := by
              simpa using
                hC.increment_lintegral_le
                  (s := (cubeFiberPoint (d := d) T n i a t.1).1)
                  (t := (cubeFiberPoint (d := d) T n i a s.1).1)
                  (cubeFiberPoint (d := d) T n i a t.1).2
                  (cubeFiberPoint (d := d) T n i a s.1).2
      _ =
          (C : ℝ≥0∞) * edist s t ^ ((((d : ℝ≥0) : ℝ) + β)) := by
            rw [edist_cubeFiberPoint_eq (d := d) T n i a s t]
      _ =
          (C : ℝ≥0∞) * edist s t ^ (1 + ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ))) := by
            congr 2
            have hd : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
              have hdNat : d = (d - 1) + 1 := by
                simpa [Nat.succ_eq_add_one] using (Nat.succ_pred_eq_of_pos (Fin.pos i)).symm
              exact_mod_cast hdNat
            change (d : ℝ) + (β : ℝ) = 1 + (((d - 1 : ℕ) : ℝ) + (β : ℝ))
            rw [hd]
            ring
/-- The right-dyadic ceil index stays below the deterministic cutoff
on any interval containing the target time. -/
private lemma dyadicRightApprox_index_le_cutoff {t T : ℝ≥0} (htT : t ≤ T) (n : ℕ) :
    Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n) ≤ TimePartition.dyadicCutoff T n := by
  exact TimePartition.dyadicCeilIndex_le_cutoff htT n

/-- The row-`n` bad event on one interval fiber records that some
adjacent clipped dyadic increment exceeds the threshold `2^(-q n)`. -/
private def intervalDyadicRowBadEvent
    (X : ℝ≥0 → Ω → E) (T q : ℝ≥0) (n : ℕ) : Set Ω :=
  {ω | ∃ k < TimePartition.dyadicCutoff T n,
      dyadicStepThreshold q n <
        dist (X (TimePartition.clippedDyadicPoint T n (k + 1)) ω) (X (TimePartition.clippedDyadicPoint T n k) ω)}

omit [MeasurableSpace Ω] [CompleteSpace E] [SecondCountableTopology E] in
/-- Outside the row bad event, every adjacent row increment is
bounded by the dyadic threshold. -/
private lemma dist_le_intervalDyadicStepThreshold_of_notMem_intervalDyadicRowBadEvent
    {X : ℝ≥0 → Ω → E} {T q : ℝ≥0} {n k : ℕ} {ω : Ω}
    (hgood : ω ∉ intervalDyadicRowBadEvent X T q n)
    (hk : k < TimePartition.dyadicCutoff T n) :
    dist (X (TimePartition.clippedDyadicPoint T n (k + 1)) ω) (X (TimePartition.clippedDyadicPoint T n k) ω) ≤
      dyadicStepThreshold q n := by
  -- Proof comment: a larger adjacent increment would give a direct witness that `ω` lies in the
  -- bad event.
  by_contra hdist
  exact hgood ⟨k, hk, lt_of_not_ge hdist⟩

/-- The refined right-dyadic index is either the doubled coarse index
or the immediately preceding refined index. -/
private lemma refinedDyadicApproxIndices_adjacent (t : ℝ≥0) (n : ℕ) :
    let j := Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n)
    let j' := Nat.ceil ((t : ℝ) * (2 : ℝ) ^ (n + 1))
    j' ≤ 2 * j ∧ 2 * j ≤ j' + 1 := by
  exact TimePartition.dyadicCeilIndex_refine_bounds t n

/-- If two interval times are ordered and within one mesh, then their
right-dyadic row indices differ by at most one. -/
private lemma dyadicApproxIndices_adjacent_of_dist_le
    {s t : ℝ≥0} {n : ℕ}
    (hst : s ≤ t)
    (hclose : dist s t ≤ (1 : ℝ) / (2 : ℝ) ^ n) :
    Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n) ≤ Nat.ceil ((s : ℝ) * (2 : ℝ) ^ n) + 1 := by
  exact TimePartition.dyadicCeilIndex_le_succ_of_dist_le hst hclose

omit [MeasurableSpace Ω] [CompleteSpace E] [SecondCountableTopology E] in
/-- On a good dyadic row, two clipped approximants within one mesh
are separated by at most one threshold jump. -/
private lemma intervalClippedDyadicApprox_pair_le_of_rowGood_of_dist_le
    {X : ℝ≥0 → Ω → E} {T q : ℝ≥0} {s t : ℝ≥0} {n : ℕ} {ω : Ω}
    (hsT : s ≤ T)
    (htT : t ≤ T)
    (hst : s ≤ t)
    (hclose : dist s t ≤ (1 : ℝ) / (2 : ℝ) ^ n)
    (hgood : ω ∉ intervalDyadicRowBadEvent X T q n) :
    dist (X (TimePartition.clippedDyadicCeilPoint T n t) ω) (X (TimePartition.clippedDyadicCeilPoint T n s) ω) ≤
      dyadicStepThreshold q n := by
  let i := Nat.ceil ((s : ℝ) * (2 : ℝ) ^ n)
  let j := Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n)
  have hij_le : j ≤ i + 1 :=
    dyadicApproxIndices_adjacent_of_dist_le (s := s) (t := t) (n := n) hst hclose
  have hij_mono : i ≤ j := by
    have hscaled : (s : ℝ) * (2 : ℝ) ^ n ≤ (t : ℝ) * (2 : ℝ) ^ n := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hst) (by positivity)
    exact Nat.ceil_mono hscaled
  by_cases hij : i = j
  · have hsame : TimePartition.clippedDyadicCeilPoint T n t = TimePartition.clippedDyadicCeilPoint T n s := by
      simp [TimePartition.clippedDyadicCeilPoint, TimePartition.dyadicCeilIndex, i, j, hij]
    have hnonneg : 0 ≤ dyadicStepThreshold q n := by
      unfold dyadicStepThreshold
      positivity
    simpa [hsame] using hnonneg
  · have hj_eq : j = i + 1 := by
      omega
    have hj_le_cutoff : j ≤ TimePartition.dyadicCutoff T n := by
      simpa [j] using dyadicRightApprox_index_le_cutoff (t := t) (T := T) htT n
    have hi_lt_cutoff : i < TimePartition.dyadicCutoff T n := by
      omega
    have hrow :
        dist (X (TimePartition.clippedDyadicPoint T n (i + 1)) ω) (X (TimePartition.clippedDyadicPoint T n i) ω) ≤
          dyadicStepThreshold q n :=
      dist_le_intervalDyadicStepThreshold_of_notMem_intervalDyadicRowBadEvent
        (X := X) (T := T) (q := q) (n := n) hgood hi_lt_cutoff
    -- Proof comment: when the row indices differ, they are consecutive, so the good-row bound
    -- applies to that adjacent pair directly.
    calc
      dist (X (TimePartition.clippedDyadicCeilPoint T n t) ω) (X (TimePartition.clippedDyadicCeilPoint T n s) ω)
          = dist (X (TimePartition.clippedDyadicPoint T n (i + 1)) ω) (X (TimePartition.clippedDyadicPoint T n i) ω) := by
              rw [show TimePartition.clippedDyadicCeilPoint T n t = TimePartition.clippedDyadicPoint T n (i + 1) by
                    simp [TimePartition.clippedDyadicCeilPoint, TimePartition.dyadicCeilIndex,
                      TimePartition.clippedDyadicPoint, i, j, hj_eq]]
              rw [show TimePartition.clippedDyadicCeilPoint T n s = TimePartition.clippedDyadicPoint T n i by
                    simp [TimePartition.clippedDyadicCeilPoint, TimePartition.dyadicCeilIndex,
                      TimePartition.clippedDyadicPoint, i]]
      _ ≤ dyadicStepThreshold q n := hrow

omit [MeasurableSpace Ω] [CompleteSpace E] [SecondCountableTopology E] in
/-- If the refined dyadic row is good, two successive clipped
approximants of one fixed interval time differ by at most one good-row increment. -/
private lemma intervalClippedDyadicApprox_step_le_of_rowGood
    {X : ℝ≥0 → Ω → E} {T q : ℝ≥0} {t : ℝ≥0} {n : ℕ} {ω : Ω}
    (htT : t ≤ T)
    (hgood : ω ∉ intervalDyadicRowBadEvent X T q (n + 1)) :
    dist (X (TimePartition.clippedDyadicCeilPoint T (n + 1) t) ω) (X (TimePartition.clippedDyadicCeilPoint T n t) ω) ≤
      dyadicStepThreshold q (n + 1) := by
  let j := Nat.ceil ((t : ℝ) * (2 : ℝ) ^ n)
  let j' := Nat.ceil ((t : ℝ) * (2 : ℝ) ^ (n + 1))
  have hcoarse :
      TimePartition.clippedDyadicCeilPoint T n t = TimePartition.clippedDyadicPoint T (n + 1) (2 * j) := by
    -- Proof comment: the coarse clipped approximant reappears on the refined row at the doubled
    -- coarse index.
    change TimePartition.clippedDyadicPoint T n j = TimePartition.clippedDyadicPoint T (n + 1) (2 * j)
    exact TimePartition.clippedDyadicPoint_refine_even T n j
  have hindices := refinedDyadicApproxIndices_adjacent t n
  dsimp [j, j'] at hindices
  rcases hindices with ⟨hj'le, htwice_le⟩
  by_cases hsame : j' = 2 * j
  · have hsamePoint :
        TimePartition.clippedDyadicCeilPoint T (n + 1) t = TimePartition.clippedDyadicCeilPoint T n t := by
      calc
        TimePartition.clippedDyadicCeilPoint T (n + 1) t = TimePartition.clippedDyadicPoint T (n + 1) j' := rfl
        _ = TimePartition.clippedDyadicPoint T (n + 1) (2 * j) := by rw [hsame]
        _ = TimePartition.clippedDyadicCeilPoint T n t := hcoarse.symm
    have hnonneg : 0 ≤ dyadicStepThreshold q (n + 1) := by
      unfold dyadicStepThreshold
      positivity
    simpa [hsamePoint] using hnonneg
  · have hadj : j' + 1 = 2 * j := by
      omega
    have hj_le : j ≤ TimePartition.dyadicCutoff T n := by
      exact dyadicRightApprox_index_le_cutoff (t := t) (T := T) htT n
    have h2j_le : 2 * j ≤ TimePartition.dyadicCutoff T (n + 1) := by
      calc
        2 * j ≤ 2 * TimePartition.dyadicCutoff T n := Nat.mul_le_mul_left 2 hj_le
        _ = TimePartition.dyadicCutoff T (n + 1) := by
          unfold TimePartition.dyadicCutoff
          simp [pow_succ, Nat.mul_left_comm, Nat.mul_comm]
    have hj'_lt : j' < TimePartition.dyadicCutoff T (n + 1) := by
      omega
    have hrow :
        dist (X (TimePartition.clippedDyadicPoint T (n + 1) (j' + 1)) ω) (X (TimePartition.clippedDyadicPoint T (n + 1) j') ω) ≤
          dyadicStepThreshold q (n + 1) :=
      dist_le_intervalDyadicStepThreshold_of_notMem_intervalDyadicRowBadEvent
        (X := X) (T := T) (q := q) (n := n + 1) hgood hj'_lt
    -- Proof comment: in the adjacent-index case, the two clipped approximants are neighboring
    -- refined-row points.
    calc
      dist (X (TimePartition.clippedDyadicCeilPoint T (n + 1) t) ω) (X (TimePartition.clippedDyadicCeilPoint T n t) ω)
          = dist (X (TimePartition.clippedDyadicPoint T (n + 1) j') ω)
              (X (TimePartition.clippedDyadicPoint T (n + 1) (j' + 1)) ω) := by
                rw [show TimePartition.clippedDyadicCeilPoint T (n + 1) t = TimePartition.clippedDyadicPoint T (n + 1) j' by rfl,
                  hcoarse, hadj]
      _ = dist (X (TimePartition.clippedDyadicPoint T (n + 1) (j' + 1)) ω)
            (X (TimePartition.clippedDyadicPoint T (n + 1) j') ω) := by
              rw [dist_comm]
      _ ≤ dyadicStepThreshold q (n + 1) := hrow

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The adjacent-edge Markov estimate on an interval fiber. -/
private lemma measureReal_intervalDyadicAdjacentIncrement_gt_threshold_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → E} {T α β C q : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    {n k : ℕ} (_hk : k < TimePartition.dyadicCutoff T n) :
    μ.real
      {ω | dyadicStepThreshold q n <
        dist (X (TimePartition.clippedDyadicPoint T n (k + 1)) ω) (X (TimePartition.clippedDyadicPoint T n k) ω)} ≤
      C * (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ))) /
        ((dyadicStepThreshold q n) ^ (α : ℝ)) := by
  let s := TimePartition.clippedDyadicPoint T n k
  let t := TimePartition.clippedDyadicPoint T n (k + 1)
  let M : ℝ := C * (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ)))
  have hs : s ∈ Set.Icc (0 : ℝ≥0) T := by
    simpa [s] using TimePartition.clippedDyadicPoint_mem_Icc T n k
  have ht : t ∈ Set.Icc (0 : ℝ≥0) T := by
    simpa [t] using TimePartition.clippedDyadicPoint_mem_Icc T n (k + 1)
  have hαpos : 0 < (α : ℝ) := by
    exact_mod_cast h.alpha_pos
  have hβpow_pos : 0 < 1 + (β : ℝ) := by
    have hβpos : 0 < (β : ℝ) := by
      exact_mod_cast h.beta_pos
    linarith
  have hδpos : 0 < dyadicStepThreshold q n := by
    unfold dyadicStepThreshold
    positivity
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hmeas :
      AEMeasurable (fun ω ↦ edist (X t ω) (X s ω) ^ (α : ℝ)) μ := by
    -- Proof comment: fixed-time increment measurability is supplied by the canonical interval
    -- owner.
    exact
      ((h.isKolmogorovProcess.measurable_edist
        (s := ⟨t, ht⟩) (t := ⟨s, hs⟩)).aemeasurable).pow_const (α : ℝ)
  have hmesh :
      edist t s ^ (1 + (β : ℝ)) ≤
        ENNReal.ofReal ((((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ)))) := by
    have hdist : dist t s ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
      simpa [s, t, dist_comm] using TimePartition.dist_clippedDyadicPoint_succ_le_mesh T n k
    have hdist_enn :
        edist t s ≤ ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ n) := by
      simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist
    have hpow :
        edist t s ^ (1 + (β : ℝ)) ≤
          (ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ n)) ^ (1 + (β : ℝ)) :=
      ENNReal.rpow_le_rpow hdist_enn hβpow_pos.le
    calc
      edist t s ^ (1 + (β : ℝ))
          ≤ (ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ n)) ^ (1 + (β : ℝ)) := hpow
      _ = ENNReal.ofReal (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ))) := by
            rw [ENNReal.ofReal_rpow_of_nonneg
              (by positivity : 0 ≤ (1 : ℝ) / (2 : ℝ) ^ n) hβpow_pos.le]
  have hlintegral :
      ∫⁻ ω, edist (X t ω) (X s ω) ^ (α : ℝ) ∂μ ≤ ENNReal.ofReal M := by
    calc
      ∫⁻ ω, edist (X t ω) (X s ω) ^ (α : ℝ) ∂μ
          ≤ (C : ℝ≥0∞) * edist t s ^ (1 + (β : ℝ)) := by
            simpa [s, t] using h.increment_lintegral_le (s := s) (t := t) hs.2 ht.2
      _ ≤ (C : ℝ≥0∞) *
            ENNReal.ofReal ((((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ)))) := by
              gcongr
      _ = ENNReal.ofReal M := by
            simp [M, ENNReal.ofReal_mul]
  -- Proof comment: the generic metric Markov bridge turns the interval moment estimate into the
  -- required real-valued tail bound.
  simpa [s, t, M, dist_comm] using
    MeasureTheory.measureReal_dist_gt_le_of_lintegral_edist_rpow_le
      (μ := μ)
      (Y := fun ω ↦ X t ω)
      (Z := fun ω ↦ X s ω)
      (hα := hαpos)
      (hδ := hδpos)
      (hM := hM_nonneg)
      hmeas
      hlintegral

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- The whole interval row bad event is controlled by summing the
adjacent-edge bounds over the finite row. -/
private lemma measureReal_intervalDyadicRowBadEvent_le_unionBound
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → E} {T α β C q : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    (n : ℕ) :
    μ.real (intervalDyadicRowBadEvent X T q n) ≤
      (Finset.range (TimePartition.dyadicCutoff T n)).sum (fun _ ↦
        C * (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ))) /
          ((dyadicStepThreshold q n) ^ (α : ℝ))) := by
  let edgeEvent : ℕ → Set Ω := fun k ↦
    {ω | dyadicStepThreshold q n <
      dist (X (TimePartition.clippedDyadicPoint T n (k + 1)) ω) (X (TimePartition.clippedDyadicPoint T n k) ω)}
  have hunion :
      intervalDyadicRowBadEvent X T q n = ⋃ k ∈ Finset.range (TimePartition.dyadicCutoff T n), edgeEvent k := by
    ext ω
    simp [intervalDyadicRowBadEvent, edgeEvent]
  -- Proof comment: the row-bad event is exactly the union of the finitely many adjacent-edge bad
  -- events.
  rw [hunion]
  calc
    μ.real (⋃ k ∈ Finset.range (TimePartition.dyadicCutoff T n), edgeEvent k)
        ≤ ∑ k ∈ Finset.range (TimePartition.dyadicCutoff T n), μ.real (edgeEvent k) :=
          MeasureTheory.measureReal_biUnion_finset_le (Finset.range (TimePartition.dyadicCutoff T n)) edgeEvent
    _ ≤ ∑ k ∈ Finset.range (TimePartition.dyadicCutoff T n),
          C * (((1 : ℝ) / (2 : ℝ) ^ n) ^ (1 + (β : ℝ))) /
            ((dyadicStepThreshold q n) ^ (α : ℝ)) := by
          refine Finset.sum_le_sum ?_
          intro k hk_range
          exact measureReal_intervalDyadicAdjacentIncrement_gt_threshold_le
            (μ := μ) (X := X) (T := T) (α := α) (β := β) (C := C) (q := q)
            h (_hk := Finset.mem_range.mp hk_range)

/-- The probability of a bad interval row decays geometrically with rate
`2^{-(β - α q)}` when `β - α q` is positive. -/
private lemma measureReal_intervalDyadicRowBadEvent_le_geometric
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → E} {T α β C q : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    (_hgap : 0 < (β : ℝ) - (α : ℝ) * q)
    (n : ℕ) :
    μ.real (intervalDyadicRowBadEvent X T q n) ≤
      ((Nat.ceil (T : ℝ) : ℝ) * C) * ((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n := by
  let mesh : ℝ := (1 : ℝ) / (2 : ℝ) ^ n
  let threshold : ℝ := dyadicStepThreshold q n
  have hbase :
      μ.real (intervalDyadicRowBadEvent X T q n) ≤
        (TimePartition.dyadicCutoff T n : ℝ) *
          (C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) := by
    calc
      μ.real (intervalDyadicRowBadEvent X T q n)
          ≤ (Finset.range (TimePartition.dyadicCutoff T n)).sum (fun _ ↦
              C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) := by
            simpa [mesh, threshold] using
              measureReal_intervalDyadicRowBadEvent_le_unionBound
                (μ := μ) (X := X) (T := T) (α := α) (β := β) (C := C) (q := q) h n
      _ = (TimePartition.dyadicCutoff T n : ℝ) *
            (C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) := by
            simp
  have hmesh_eq :
      mesh = (2 : ℝ) ^ (-(n : ℝ)) := by
    calc
      mesh = (1 / 2 : ℝ) ^ n := by
        dsimp [mesh]
        simp [one_div]
      _ = (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg (by positivity : 0 ≤ (2 : ℝ))]
        rw [Real.rpow_natCast]
        simp [one_div]
  have hratio :
      C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ)) =
        C * ((2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n := by
    have hthreshold_eq :
        threshold = (2 : ℝ) ^ (-((q : ℝ) * n)) := by
      rfl
    have hnum :
        mesh ^ (1 + (β : ℝ)) = (2 : ℝ) ^ ((-(n : ℝ)) * (1 + (β : ℝ))) := by
      rw [hmesh_eq, ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    have hden :
        threshold ^ (α : ℝ) = (2 : ℝ) ^ ((-((q : ℝ) * n)) * (α : ℝ)) := by
      rw [hthreshold_eq, ← Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
    have hquot :
        mesh ^ (1 + (β : ℝ)) / (threshold ^ (α : ℝ)) =
          (2 : ℝ) ^ (((-(n : ℝ)) * (1 + (β : ℝ))) - ((-((q : ℝ) * n)) * (α : ℝ))) := by
      rw [hnum, hden, ← Real.rpow_sub zero_lt_two]
    calc
      C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))
          = C * (mesh ^ (1 + (β : ℝ)) / (threshold ^ (α : ℝ))) := by ring
      _ = C *
            (2 : ℝ) ^ (((-(n : ℝ)) * (1 + (β : ℝ))) - ((-((q : ℝ) * n)) * (α : ℝ))) := by
              rw [hquot]
      _ = C * (2 : ℝ) ^ (((α : ℝ) * q - (1 + (β : ℝ))) * n) := by
            congr 2
            ring
      _ = C * ((2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n := by
            rw [← Real.rpow_natCast, Real.rpow_mul (by positivity : 0 ≤ (2 : ℝ))]
  have hcutoff :
      (TimePartition.dyadicCutoff T n : ℝ) = (Nat.ceil (T : ℝ) : ℝ) * (2 : ℝ) ^ n := by
    unfold TimePartition.dyadicCutoff
    simp [Nat.cast_mul, Nat.cast_pow]
  have hfinal :
      (TimePartition.dyadicCutoff T n : ℝ) *
          (C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) =
        ((Nat.ceil (T : ℝ) : ℝ) * C) * ((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n := by
    rw [hcutoff, hratio]
    calc
      ((Nat.ceil (T : ℝ) : ℝ) * (2 : ℝ) ^ n) *
          (C * ((2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n)
          = ((Nat.ceil (T : ℝ) : ℝ) * C) *
              ((2 : ℝ) ^ n * ((2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n) := by
                ring
      _ = ((Nat.ceil (T : ℝ) : ℝ) * C) *
            ((((2 : ℝ) ^ (1 : ℝ)) *
                (2 : ℝ) ^ ((α : ℝ) * q - (1 + (β : ℝ)))) ^ n) := by
              rw [show (2 : ℝ) ^ n = ((2 : ℝ) ^ (1 : ℝ)) ^ n by simp, ← mul_pow]
      _ = ((Nat.ceil (T : ℝ) : ℝ) * C) *
            (((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n) := by
              congr 2
              rw [← Real.rpow_add zero_lt_two]
              congr 1
              ring
  -- Proof comment: after the finite union bound, the remaining arithmetic collapses to one
  -- geometric factor in the row number.
  calc
    μ.real (intervalDyadicRowBadEvent X T q n)
        ≤ (TimePartition.dyadicCutoff T n : ℝ) *
            (C * (mesh ^ (1 + (β : ℝ))) / (threshold ^ (α : ℝ))) := hbase
    _ = ((Nat.ceil (T : ℝ) : ℝ) * C) * ((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n := hfinal

/-- The interval row-bad masses are summable as soon as
`q < β / α`. -/
private lemma summable_measureReal_intervalDyadicRowBadEvent
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : ℝ≥0 → Ω → E} {T α β C q : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    (hq : (q : ℝ) < β / α) :
    Summable (fun n : ℕ => μ.real (intervalDyadicRowBadEvent X T q n)) := by
  have hαpos : 0 < (α : ℝ) := by
    exact_mod_cast h.alpha_pos
  have hgap : 0 < (β : ℝ) - (α : ℝ) * q := by
    have hmul_lt : (q : ℝ) * α < β := by
      exact (lt_div_iff₀ hαpos).mp hq
    nlinarith [hmul_lt]
  let ρ : ℝ := (2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hρ_lt_one : ρ < 1 := by
    dsimp [ρ]
    have hexp_neg : ((α : ℝ) * q - (β : ℝ)) < 0 := by
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2 : ℝ)) hexp_neg
  have hgeom :
      Summable (fun n : ℕ ↦ ((Nat.ceil (T : ℝ) : ℝ) * C) * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left ((Nat.ceil (T : ℝ) : ℝ) * C)
  refine Summable.of_nonneg_of_le ?_ ?_ hgeom
  · intro n
    exact MeasureTheory.measureReal_nonneg
  · intro n
    simpa [ρ] using
      measureReal_intervalDyadicRowBadEvent_le_geometric
        (μ := μ) (X := X) (T := T) (α := α) (β := β) (C := C) (q := q) h hgap n

/-- One coordinate-fiber bad-row event is the interval bad-row event
for the corresponding translated fiber process. -/
private def cubeDyadicFiberBadEvent
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    (T q : ℝ≥0) (n : ℕ) (i : Fin d) (a : cubeFiberAnchor (d := d) T n i) : Set Ω :=
  intervalDyadicRowBadEvent
    (fun u ω ↦ X (cubeFiberPoint (d := d) T n i a u).1 ω)
    (2 * T)
    q
    n

/-- The cube row-bad event is the finite union of all bad coordinate
fibers at the fixed dyadic level `n`. -/
private def cubeDyadicRowBadEvent
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    (T q : ℝ≥0) (n : ℕ) : Set Ω :=
  ⋃ i : Fin d, ⋃ a : cubeFiberAnchor (d := d) T n i,
    cubeDyadicFiberBadEvent (d := d) X T q n i a

/-- The boundary-inclusive anchor family on one fiber has
cardinality `(TimePartition.dyadicCutoff (2 * T) n + 1)^(d - 1)`. -/
private lemma cubeFiberAnchor_card
    (T : ℝ≥0) (n : ℕ) (i : Fin d) :
    Fintype.card (cubeFiberAnchor (d := d) T n i) = (TimePartition.dyadicCutoff (2 * T) n + 1) ^ (d - 1) := by
  have hdomain : Fintype.card {j : Fin d // j ≠ i} = d - 1 := by
    rw [Fintype.card_of_subtype {j : Fin d | j ≠ i}]
    · rw [Finset.filter_not, Finset.filter_eq' _ i, ite_eq_left (Finset.mem_univ _),
        Finset.card_sdiff, Finset.card_univ]
      simp
    · simp
  -- Proof comment: once the excluded coordinate set has size `d - 1`, the anchors are just
  -- functions from that finite set into the row index set.
  dsimp [cubeFiberAnchor]
  rw [Fintype.card_fun, hdomain, Fintype.card_fin]

/-- After adding the terminal anchor, the number of frozen coordinate
choices is still bounded by an `n`-independent horizon factor times the mesh factor. -/
private lemma cubeFiberAnchor_count_le_geometric
    (T : ℝ≥0) (n : ℕ) :
    (((TimePartition.dyadicCutoff (2 * T) n + 1 : ℕ) : ℝ) ^ (d - 1)) ≤
      (((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) ^ (d - 1)) * ((2 : ℝ) ^ n) ^ (d - 1) := by
  let A : ℝ := (Nat.ceil ((2 : ℝ) * T) : ℝ) + 1
  have hone_pow_nat : 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Nat.two_pow_pos n)
  have hone_pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hone_pow_nat
  have hbase :
      ((TimePartition.dyadicCutoff (2 * T) n + 1 : ℕ) : ℝ) ≤ A * (2 : ℝ) ^ n := by
    calc
      ((TimePartition.dyadicCutoff (2 * T) n + 1 : ℕ) : ℝ)
          = (TimePartition.dyadicCutoff (2 * T) n : ℝ) + 1 := by
              norm_num
      _ = (Nat.ceil ((2 : ℝ) * T) : ℝ) * (2 : ℝ) ^ n + 1 := by
            simp [TimePartition.dyadicCutoff, Nat.cast_mul, Nat.cast_pow]
      _ ≤ (Nat.ceil ((2 : ℝ) * T) : ℝ) * (2 : ℝ) ^ n + (2 : ℝ) ^ n := by
            gcongr
      _ = A * (2 : ℝ) ^ n := by
            dsimp [A]
            ring
  have hpow :
      (((TimePartition.dyadicCutoff (2 * T) n + 1 : ℕ) : ℝ) ^ (d - 1)) ≤
        (A * (2 : ℝ) ^ n) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) hbase (d - 1)
  simpa [A, mul_pow] using hpow

/-- The cube row-bad event is bounded by summing the interval
fiber-event estimates over all coordinates and all anchors. -/
private lemma measureReal_cubeDyadicRowBadEvent_le_fiberSum
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : EuclideanSpace ℝ (Fin d) → Ω → E} {T α β C q : ℝ≥0}
    (hβ : 0 < β)
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C)
    (hgap : 0 < (β : ℝ) - (α : ℝ) * q)
    (n : ℕ) :
    μ.real (cubeDyadicRowBadEvent (d := d) X T q n) ≤
      ∑ i : Fin d, ∑ _a : cubeFiberAnchor (d := d) T n i,
        ((((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) * C) *
          ((2 : ℝ) ^
            ((α : ℝ) * q - ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)))) ^ n) := by
  have hfiberGap :
      0 < ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)) - (α : ℝ) * q := by
    have hnonneg : 0 ≤ (((d - 1 : ℕ) : ℝ≥0) : ℝ) := by positivity
    linarith
  have hrewrite :
      cubeDyadicRowBadEvent (d := d) X T q n =
        ⋃ i ∈ (Finset.univ : Finset (Fin d)),
          ⋃ a ∈ (Finset.univ : Finset (cubeFiberAnchor (d := d) T n i)),
            cubeDyadicFiberBadEvent (d := d) X T q n i a := by
    ext ω
    simp [cubeDyadicRowBadEvent, cubeDyadicFiberBadEvent]
  rw [hrewrite]
  calc
    μ.real
        (⋃ i ∈ (Finset.univ : Finset (Fin d)),
          ⋃ a ∈ (Finset.univ : Finset (cubeFiberAnchor (d := d) T n i)),
            cubeDyadicFiberBadEvent (d := d) X T q n i a)
        ≤
          ∑ i ∈ (Finset.univ : Finset (Fin d)),
            μ.real
              (⋃ a ∈ (Finset.univ : Finset (cubeFiberAnchor (d := d) T n i)),
                cubeDyadicFiberBadEvent (d := d) X T q n i a) := by
          exact
            MeasureTheory.measureReal_biUnion_finset_le
              (μ := μ)
              (Finset.univ : Finset (Fin d))
              (fun i ↦
                ⋃ a ∈ (Finset.univ : Finset (cubeFiberAnchor (d := d) T n i)),
                  cubeDyadicFiberBadEvent (d := d) X T q n i a)
    _ ≤
        ∑ i ∈ (Finset.univ : Finset (Fin d)),
          ∑ a ∈ (Finset.univ : Finset (cubeFiberAnchor (d := d) T n i)),
            μ.real (cubeDyadicFiberBadEvent (d := d) X T q n i a) := by
          refine Finset.sum_le_sum ?_
          intro i _
          exact
            MeasureTheory.measureReal_biUnion_finset_le
              (μ := μ)
              (Finset.univ : Finset (cubeFiberAnchor (d := d) T n i))
              (fun a ↦ cubeDyadicFiberBadEvent (d := d) X T q n i a)
    _ ≤
        ∑ i ∈ (Finset.univ : Finset (Fin d)),
          ∑ _a ∈ (Finset.univ : Finset (cubeFiberAnchor (d := d) T n i)),
            ((((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) * C) *
              ((2 : ℝ) ^
                ((α : ℝ) * q - ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)))) ^ n) := by
          refine Finset.sum_le_sum ?_
          intro i _
          refine Finset.sum_le_sum ?_
          intro a _
          have hfiber :
              IsKolmogorovProcessOnIcc μ
                (fun u ω ↦ X (cubeFiberPoint (d := d) T n i a u).1 ω)
                (2 * T) α (((d - 1 : ℕ) : ℝ≥0) + β) C :=
            cubeFiberProcess_isKolmogorovProcessOnIcc
              (μ := μ) (X := X) (α := α) (β := β) (T := T) (C := C)
              hβ hC n i a
          -- Proof comment: each fiber is a genuine one-dimensional Kolmogorov process, so the
          -- interval geometric estimate applies with exponent parameter `(d - 1) + β`.
          have hfiberMeasure :
              μ.real (cubeDyadicFiberBadEvent (d := d) X T q n i a) ≤
                (((Nat.ceil ((2 : ℝ) * T) : ℝ) * C) *
                  ((2 : ℝ) ^
                    ((α : ℝ) * q - ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)))) ^ n) := by
            simpa [cubeDyadicFiberBadEvent] using
              measureReal_intervalDyadicRowBadEvent_le_geometric
                (μ := μ)
                (X := fun u ω ↦ X (cubeFiberPoint (d := d) T n i a u).1 ω)
                (T := 2 * T)
                (α := α)
                (β := (((d - 1 : ℕ) : ℝ≥0) + β))
                (C := C)
                (q := q)
                hfiber
                hfiberGap
                n
          have hconst :
              ((Nat.ceil ((2 : ℝ) * T) : ℝ) * C) ≤
                (((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) * C) := by
            nlinarith [show (0 : ℝ) ≤ C by positivity]
          calc
            μ.real (cubeDyadicFiberBadEvent (d := d) X T q n i a) ≤
                (((Nat.ceil ((2 : ℝ) * T) : ℝ) * C) *
                  ((2 : ℝ) ^
                    ((α : ℝ) * q - ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)))) ^ n) :=
              hfiberMeasure
            _ ≤
                ((((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) * C) *
                  ((2 : ℝ) ^
                    ((α : ℝ) * q - ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)))) ^ n) := by
                  gcongr
    _ = ∑ i : Fin d, ∑ _a : cubeFiberAnchor (d := d) T n i,
          ((((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) * C) *
            ((2 : ℝ) ^
              ((α : ℝ) * q - ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)))) ^ n) := by
          simp

/-- After counting the finite family of coordinate fibers, the cube
row-bad masses still satisfy a geometric decay in the dyadic level. -/
private lemma measureReal_cubeDyadicRowBadEvent_le_geometric
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : EuclideanSpace ℝ (Fin d) → Ω → E} {T α β C q : ℝ≥0}
    (hβ : 0 < β)
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C)
    (hgap : 0 < (β : ℝ) - (α : ℝ) * q)
    (n : ℕ) :
    μ.real (cubeDyadicRowBadEvent (d := d) X T q n) ≤
      (((d : ℝ) * ((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) ^ d * C) *
        ((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n) := by
  by_cases hd0 : d = 0
  · subst hd0
    -- Proof comment: in dimension `0` there are no coordinate fibers, so the cube bad event is
    -- empty and the geometric bound is trivial.
    simp [cubeDyadicRowBadEvent]
  · let A : ℝ := (Nat.ceil ((2 : ℝ) * T) : ℝ) + 1
    let ρ₀ : ℝ := (2 : ℝ) ^ ((α : ℝ) * q - ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)))
    let ρ : ℝ := (2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hbase :=
      measureReal_cubeDyadicRowBadEvent_le_fiberSum
        (μ := μ) (X := X) (T := T) (α := α) (β := β) (C := C) (q := q)
        hβ hC hgap n
    have hcount :
        ∑ i : Fin d, ∑ _a : cubeFiberAnchor (d := d) T n i, (A * C) * ρ₀ ^ n =
          (d : ℝ) * (((TimePartition.dyadicCutoff (2 * T) n + 1 : ℕ) : ℝ) ^ (d - 1)) * ((A * C) * ρ₀ ^ n) := by
      -- Proof comment: every coordinate contributes the same number of anchors, so the double sum
      -- collapses to the product of the number of coordinates, the number of anchors, and one
      -- fiber contribution.
      simp [A, mul_assoc, mul_left_comm, mul_comm]
    have hA_pow : A ^ (d - 1) * A = A ^ d := by
      rw [mul_comm, ← pow_succ']
      congr
      omega
    have htwo_pow :
        ((2 : ℝ) ^ n) ^ (d - 1) = ((2 : ℝ) ^ (d - 1)) ^ n := by
      calc
        ((2 : ℝ) ^ n) ^ (d - 1) = (2 : ℝ) ^ (n * (d - 1)) := by
          rw [pow_mul]
        _ = (2 : ℝ) ^ ((d - 1) * n) := by rw [Nat.mul_comm]
        _ = ((2 : ℝ) ^ (d - 1)) ^ n := by
          rw [pow_mul]
    have hρ_merge :
        ((2 : ℝ) ^ n) ^ (d - 1) * ρ₀ ^ n = ρ ^ n := by
      rw [htwo_pow, ← mul_pow]
      have hρ_base : (2 : ℝ) ^ (d - 1) * ρ₀ = ρ := by
        dsimp [ρ, ρ₀]
        have hcast :
            ((((d - 1 : ℕ) : ℝ≥0) + β : ℝ)) =
              ((d - 1 : ℕ) : ℝ) + β := by
          rfl
        rw [show (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ ((d - 1 : ℕ) : ℝ) by
              rw [Real.rpow_natCast]]
        rw [← Real.rpow_add zero_lt_two]
        rw [hcast]
        congr 1
        ring
      rw [hρ_base]
    calc
      μ.real (cubeDyadicRowBadEvent (d := d) X T q n) ≤
          ∑ i : Fin d, ∑ _a : cubeFiberAnchor (d := d) T n i, (A * C) * ρ₀ ^ n := by
            simpa [A, ρ₀] using hbase
      _ = (d : ℝ) * (((TimePartition.dyadicCutoff (2 * T) n + 1 : ℕ) : ℝ) ^ (d - 1)) * ((A * C) * ρ₀ ^ n) :=
            hcount
      _ ≤ (d : ℝ) * (A ^ (d - 1) * ((2 : ℝ) ^ n) ^ (d - 1)) * ((A * C) * ρ₀ ^ n) := by
            gcongr
            exact cubeFiberAnchor_count_le_geometric (d := d) T n
      _ = (d : ℝ) * (A ^ (d - 1) * A) * C * (((2 : ℝ) ^ n) ^ (d - 1) * ρ₀ ^ n) := by
            ring
      _ = (d : ℝ) * A ^ d * C * ρ ^ n := by
            rw [hA_pow, hρ_merge]
      _ = (((d : ℝ) * A ^ d * C) * ρ ^ n) := by ring
      _ = (((d : ℝ) * ((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) ^ d * C) *
            ((2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))) ^ n) := by
            simp [A, ρ]

/-- The cube row-bad masses are summable whenever `q < β / α`. -/
private lemma summable_measureReal_cubeDyadicRowBadEvent
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : EuclideanSpace ℝ (Fin d) → Ω → E} {T α β C q : ℝ≥0}
    (hβ : 0 < β)
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C)
    (hq : (q : ℝ) < β / α) :
    Summable (fun n : ℕ ↦ μ.real (cubeDyadicRowBadEvent (d := d) X T q n)) := by
  have hαpos : 0 < (α : ℝ) := hC.p_pos
  have hgap : 0 < (β : ℝ) - (α : ℝ) * q := by
    have hmul_lt : (q : ℝ) * α < β := by
      exact (lt_div_iff₀ hαpos).mp hq
    nlinarith
  let ρ : ℝ := (2 : ℝ) ^ ((α : ℝ) * q - (β : ℝ))
  have hρ_nonneg : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hρ_lt_one : ρ < 1 := by
    dsimp [ρ]
    have hexp_neg : ((α : ℝ) * q - (β : ℝ)) < 0 := by
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2 : ℝ)) hexp_neg
  have hgeom :
      Summable
        (fun n : ℕ ↦
          (((d : ℝ) * ((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) ^ d * C) * ρ ^ n)) :=
    (summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left
      (((d : ℝ) * ((Nat.ceil ((2 : ℝ) * T) : ℝ) + 1) ^ d * C))
  refine Summable.of_nonneg_of_le ?_ ?_ hgeom
  · intro n
    exact MeasureTheory.measureReal_nonneg
  · intro n
    simpa [ρ] using
      measureReal_cubeDyadicRowBadEvent_le_geometric
        (μ := μ) (X := X) (T := T) (α := α) (β := β) (C := C) (q := q)
        hβ hC hgap n

/-- Choose a concrete cube row after which all later dyadic rows are
good along one sample path. -/
private noncomputable def eventualCubeGoodRowStart
    {X : EuclideanSpace ℝ (Fin d) → Ω → E} {T q : ℝ≥0} {ω : Ω}
    (hgood : ∀ᶠ n in Filter.atTop, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n) : ℕ :=
  Classical.choose (Filter.eventually_atTop.mp hgood)

omit [MeasurableSpace Ω] [CompleteSpace E] [SecondCountableTopology E] in
/-- Every cube row at or beyond the chosen index is good. -/
private lemma eventualCubeGoodRowStart_spec
    {X : EuclideanSpace ℝ (Fin d) → Ω → E} {T q : ℝ≥0} {ω : Ω}
    (hgood : ∀ᶠ n in Filter.atTop, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n) :
    ∀ n ≥ eventualCubeGoodRowStart (d := d) (X := X) (T := T) (q := q) hgood,
      ω ∉ cubeDyadicRowBadEvent (d := d) X T q n :=
  Classical.choose_spec (Filter.eventually_atTop.mp hgood)

/-- One cube coordinate is approximated by translating it into
`[0, 2T]`, applying the interval dyadic approximation there, and translating back by `-T`. -/
private noncomputable def cubeClippedDyadicApproxCoordinate
    (T : ℝ≥0) (x : ℝ) (n : ℕ) : ℝ :=
  ((TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (x + T)) : ℝ≥0) : ℝ) - T

/-- The translated dyadic coordinate uses the right-dyadic ceil index
of the shifted coordinate `x + T`. -/
private noncomputable def cubeDyadicApproxIndex
    (T : ℝ≥0) (x : ℝ) (n : ℕ) : ℕ :=
  TimePartition.dyadicCeilIndex n (Real.toNNReal (x + T))

/-- On cube coordinates, the translated dyadic approximation is the
shifted interval dyadic point at the corresponding ceil index. -/
private lemma cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub
    {T : ℝ≥0} {x : ℝ}
    (hx : x ∈ Set.Icc (-(T : ℝ)) (T : ℝ)) (n : ℕ) :
    cubeClippedDyadicApproxCoordinate T x n =
      ((TimePartition.clippedDyadicPoint (2 * T) n (cubeDyadicApproxIndex T x n) : NNReal) : ℝ) - T := by
  rfl

/-- The translated coordinatewise dyadic approximation stays inside
the cube interval `[-T, T]`. -/
private lemma cubeClippedDyadicApproxCoordinate_mem_Icc
    {T : ℝ≥0} {x : ℝ} (n : ℕ) :
    cubeClippedDyadicApproxCoordinate T x n ∈ Set.Icc (-(T : ℝ)) (T : ℝ) := by
  have hclip :
      TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (x + T)) ∈
        Set.Icc (0 : ℝ≥0) (2 * T) :=
    TimePartition.clippedDyadicCeilPoint_mem_Icc (2 * T) n (Real.toNNReal (x + T))
  have hclip_nonneg :
      (0 : ℝ) ≤ (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (x + T)) : ℝ) := by
    exact_mod_cast hclip.1
  have hclip_le :
      (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (x + T)) : ℝ) ≤
        (2 : ℝ) * T := by
    exact_mod_cast hclip.2
  constructor
  · dsimp [cubeClippedDyadicApproxCoordinate]
    linarith
  · dsimp [cubeClippedDyadicApproxCoordinate]
    linarith

/-- The translated coordinatewise dyadic approximation converges back
to the original cube coordinate. -/
private lemma tendsto_cubeClippedDyadicApproxCoordinate
    {T : ℝ≥0} {x : ℝ}
    (hx : x ∈ Set.Icc (-(T : ℝ)) (T : ℝ)) :
    Filter.Tendsto (cubeClippedDyadicApproxCoordinate T x) Filter.atTop (nhds x) := by
  have hx_nonneg : 0 ≤ x + T := by
    linarith [hx.1]
  have hx_le : Real.toNNReal (x + T) ≤ 2 * T := by
    rw [Real.toNNReal_of_nonneg hx_nonneg]
    have hx_le' : x + T ≤ (2 : ℝ) * T := by
      linarith [hx.2]
    exact hx_le'
  have hbase :
      Filter.Tendsto
        (fun n ↦ ((TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (x + T)) : ℝ≥0) : ℝ))
        Filter.atTop
        (nhds (x + T)) := by
    -- Proof comment: first use the clipped dyadic ceiling approximation theorem on `[0, 2T]`,
    -- then coerce the limit from `NNReal` back to `ℝ`.
    have hcont : Continuous (fun z : ℝ≥0 ↦ (z : ℝ)) := continuous_subtype_val
    have h := (hcont.continuousAt (x := Real.toNNReal (x + T))).tendsto.comp
      (TimePartition.tendsto_clippedDyadicCeilPoint (2 * T) ⟨bot_le, hx_le⟩)
    rw [Real.coe_toNNReal (x + T) hx_nonneg] at h
    exact h
  -- Proof comment: subtracting the fixed translation parameter `T` recovers the original cube
  -- coordinate.
  have hshift :
      Filter.Tendsto
        (fun n ↦ ((TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (x + T)) : ℝ≥0) : ℝ) - T)
        Filter.atTop
        (nhds ((x + T) - T)) := by
    exact hbase.sub
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ ↦ (T : ℝ)) Filter.atTop (nhds (T : ℝ)))
  rw [add_sub_cancel_right] at hshift
  exact hshift

/-- The cube dyadic approximation is obtained by
applying the translated one-dimensional approximation to every coordinate. -/
private noncomputable def cubeClippedDyadicApprox
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n : ℕ) :
    euclideanClosedCube d (T : ℝ) :=
  ⟨WithLp.toLp 2 (fun i : Fin d ↦ cubeClippedDyadicApproxCoordinate T (t.1 i) n), by
    apply mem_euclideanClosedCube_iff.mpr
    intro i
    exact cubeClippedDyadicApproxCoordinate_mem_Icc (T := T) (x := t.1 i) n⟩

/-- Each coordinate of the cube dyadic approximation is the translated clipped dyadic sample. -/
private lemma cubeClippedDyadicApprox_apply
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n : ℕ) (i : Fin d) :
    (cubeClippedDyadicApprox (d := d) T t n : EuclideanSpace ℝ (Fin d)) i =
      cubeClippedDyadicApproxCoordinate T (t.1 i) n := by
  simp [cubeClippedDyadicApprox]

/-- Every cube dyadic-approximant coordinate is a shifted interval
dyadic point at the translated ceil index. -/
private lemma cubeClippedDyadicApprox_apply_eq_dyadicPointUpTo_sub
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n : ℕ) (i : Fin d) :
    (cubeClippedDyadicApprox (d := d) T t n : EuclideanSpace ℝ (Fin d)) i =
      ((TimePartition.clippedDyadicPoint (2 * T) n (cubeDyadicApproxIndex T (t.1 i) n) : NNReal) : ℝ) - T := by
  -- Proof comment: this is the coordinate normal form used later to match dyadic approximants to
  -- repaired coordinate fibers.
  rw [cubeClippedDyadicApprox_apply]
  exact cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub (T := T) (x := t.1 i) (mem_euclideanClosedCube_iff.mp t.2 i) n

/-- The row-step chain replaces the first `m` coordinates of the row
`n` approximant by the row `n + 1` values and leaves the remaining coordinates unchanged. -/
private noncomputable def cubeStepChainPoint
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) :
    euclideanClosedCube d (T : ℝ) :=
  ⟨WithLp.toLp 2 fun i : Fin d =>
      if i.1 < m then
        cubeClippedDyadicApproxCoordinate T (t.1 i) (n + 1)
      else
        cubeClippedDyadicApproxCoordinate T (t.1 i) n, by
    apply mem_euclideanClosedCube_iff.mpr
    intro i
    by_cases hi : i.1 < m
    · -- Proof comment: replaced coordinates still lie in the cube because each translated
      -- one-dimensional approximant does.
      simpa [hi] using
        cubeClippedDyadicApproxCoordinate_mem_Icc (T := T) (x := t.1 i) (n := n + 1)
    · -- Proof comment: untouched coordinates keep their row-`n` dyadic value, which stays in the
      -- same interval.
      simpa [hi] using
        cubeClippedDyadicApproxCoordinate_mem_Icc (T := T) (x := t.1 i) (n := n)⟩

/-- The coordinate formula for the row-step chain is just the defining
piecewise replacement. -/
private lemma cubeStepChainPoint_apply
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (i : Fin d) :
    (cubeStepChainPoint (d := d) T t n m : EuclideanSpace ℝ (Fin d)) i =
      if i.1 < m then
        cubeClippedDyadicApproxCoordinate T (t.1 i) (n + 1)
      else
        cubeClippedDyadicApproxCoordinate T (t.1 i) n := by
  simp [cubeStepChainPoint]

/-- The row-step chain starts at the row-`n` dyadic approximant. -/
private lemma cubeStepChainPoint_zero
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n : ℕ) :
    cubeStepChainPoint (d := d) T t n 0 = cubeClippedDyadicApprox (d := d) T t n := by
  ext i
  -- Proof comment: with `m = 0`, no coordinate has been replaced yet.
  simp [cubeStepChainPoint_apply, cubeClippedDyadicApprox_apply]

/-- After replacing all `d` coordinates, the row-step chain lands on
the row `n + 1` dyadic approximant. -/
private lemma cubeStepChainPoint_all
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n : ℕ) :
    cubeStepChainPoint (d := d) T t n d = cubeClippedDyadicApprox (d := d) T t (n + 1) := by
  ext i
  -- Proof comment: every `Fin d` index satisfies `i.1 < d`, so all coordinates have been
  -- replaced by the refined row values.
  have hi : i.1 < d := i.2
  simp [cubeStepChainPoint_apply, cubeClippedDyadicApprox_apply, hi]

/-- Each translated cube dyadic index stays below the dyadic cutoff
for the shifted interval `[0, 2T]`. -/
private lemma cubeDyadicApproxIndex_le_cutoff
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n : ℕ) (i : Fin d) :
    cubeDyadicApproxIndex T (t.1 i) n ≤ TimePartition.dyadicCutoff (2 * T) n := by
  have hi := mem_euclideanClosedCube_iff.mp t.2 i
  have hnonneg : 0 ≤ t.1 i + T := by
    linarith [hi.1]
  have hle : Real.toNNReal (t.1 i + T) ≤ 2 * T := by
    rw [Real.toNNReal_of_nonneg hnonneg]
    change t.1 i + T ≤ (2 : ℝ) * T
    linarith [hi.2]
  -- Proof comment: translating a cube coordinate by `+T` moves it into `[0, 2T]`, where the
  -- standard interval cutoff estimate applies unchanged.
  simpa [cubeDyadicApproxIndex, TimePartition.dyadicCeilIndex, Real.toNNReal_of_nonneg hnonneg] using
    dyadicRightApprox_index_le_cutoff
      (t := Real.toNNReal (t.1 i + T))
      (T := 2 * T)
      hle
      n

/-- Doubling a coarse translated cube dyadic index lands in the next
refined cutoff row. -/
private lemma two_mul_cubeDyadicApproxIndex_le_refinedCutoff
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n : ℕ) (i : Fin d) :
    2 * cubeDyadicApproxIndex T (t.1 i) n ≤ TimePartition.dyadicCutoff (2 * T) (n + 1) := by
  calc
    2 * cubeDyadicApproxIndex T (t.1 i) n ≤ 2 * TimePartition.dyadicCutoff (2 * T) n := by
      exact Nat.mul_le_mul_left 2 (cubeDyadicApproxIndex_le_cutoff (d := d) T t n i)
    _ = TimePartition.dyadicCutoff (2 * T) (n + 1) := by
      unfold TimePartition.dyadicCutoff
      simp [pow_succ, Nat.mul_assoc, Nat.mul_comm]

/-- The `m`-th row-step chain comparison is controlled by one
refined-row coordinate fiber whose earlier coordinates are already refined and whose later
coordinates are the doubled coarse anchors. -/
private noncomputable def cubeStepChainAnchor
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (hm : m < d) :
    cubeFiberAnchor (d := d) T (n + 1) ⟨m, hm⟩ :=
  fun j =>
    if hj : j.1.1 < m then
      ⟨cubeDyadicApproxIndex T (t.1 j.1) (n + 1), by
        exact lt_of_le_of_lt
          (cubeDyadicApproxIndex_le_cutoff (d := d) T t (n + 1) j.1)
          (Nat.lt_succ_self _)⟩
    else
      ⟨2 * cubeDyadicApproxIndex T (t.1 j.1) n, by
        exact lt_of_le_of_lt
          (two_mul_cubeDyadicApproxIndex_le_refinedCutoff (d := d) T t n j.1)
          (Nat.lt_succ_self _)⟩

/-- The `m`-th row-step chain point is the corresponding refined-row
fiber point evaluated at the coarse translated dyadic time of the varying coordinate. -/
private lemma cubeStepChainPoint_eq_cubeFiberPoint_coarse
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (hm : m < d) :
    cubeStepChainPoint (d := d) T t n m =
      cubeFiberPoint
        (d := d)
        T
        (n + 1)
        ⟨m, hm⟩
        (cubeStepChainAnchor (d := d) T t n m hm)
        (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 ⟨m, hm⟩ + T))) := by
  ext k
  let i : Fin d := ⟨m, hm⟩
  by_cases hk : k = i
  · subst hk
    -- Proof comment: on the varying coordinate, both sides are the same translated coarse dyadic
    -- approximation of `t`.
    simp [i, cubeStepChainPoint_apply, cubeFiberPoint_apply_same, cubeClippedDyadicApproxCoordinate,
      TimePartition.clippedDyadicCeilPoint, TimePartition.clippedDyadicPoint]
  · have hk' : k ≠ i := hk
    by_cases hlt : k.1 < m
    · -- Proof comment: earlier coordinates were already refined, so the fiber anchor stores the
      -- refined row-`n + 1` dyadic value directly.
      calc
        (cubeStepChainPoint (d := d) T t n m : EuclideanSpace ℝ (Fin d)) k
            = cubeClippedDyadicApproxCoordinate T (t.1 k) (n + 1) := by
                simp [cubeStepChainPoint_apply, hlt]
        _ = ((TimePartition.clippedDyadicPoint (2 * T) (n + 1) (cubeDyadicApproxIndex T (t.1 k) (n + 1)) :
              NNReal) : ℝ) - T := by
              exact cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub
                (T := T) (x := t.1 k) (mem_euclideanClosedCube_iff.mp t.2 k) (n + 1)
        _ = (cubeFiberPoint
              (d := d)
              T
              (n + 1)
              i
              (cubeStepChainAnchor (d := d) T t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 i + T))) :
                EuclideanSpace ℝ (Fin d)) k := by
              symm
              rw [cubeFiberPoint_apply_ne (d := d) (T := T) (n := n + 1) (i := i) (j := k)
                (a := cubeStepChainAnchor (d := d) T t n m hm)
                (u := TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 i + T))) hk']
              simp [cubeStepChainAnchor, i, hlt]
    · -- Proof comment: later coordinates still sit at the coarse row, which the refined row sees
      -- again at the doubled coarse index.
      calc
        (cubeStepChainPoint (d := d) T t n m : EuclideanSpace ℝ (Fin d)) k
            = cubeClippedDyadicApproxCoordinate T (t.1 k) n := by
                simp [cubeStepChainPoint_apply, hlt]
        _ = ((TimePartition.clippedDyadicPoint (2 * T) n (cubeDyadicApproxIndex T (t.1 k) n) : NNReal) : ℝ) - T := by
              exact cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub
                (T := T) (x := t.1 k) (mem_euclideanClosedCube_iff.mp t.2 k) n
        _ = ((TimePartition.clippedDyadicPoint (2 * T) (n + 1) (2 * cubeDyadicApproxIndex T (t.1 k) n) :
              NNReal) : ℝ) - T := by
              rw [← TimePartition.clippedDyadicPoint_refine_even]
        _ = (cubeFiberPoint
              (d := d)
              T
              (n + 1)
              i
              (cubeStepChainAnchor (d := d) T t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 i + T))) :
                EuclideanSpace ℝ (Fin d)) k := by
              symm
              rw [cubeFiberPoint_apply_ne (d := d) (T := T) (n := n + 1) (i := i) (j := k)
                (a := cubeStepChainAnchor (d := d) T t n m hm)
                (u := TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 i + T))) hk']
              simp [cubeStepChainAnchor, i, hlt]

/-- The next row-step chain point is the same refined-row fiber
point evaluated at the refined translated dyadic time of the varying coordinate. -/
private lemma cubeStepChainPoint_eq_cubeFiberPoint_refined
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (hm : m < d) :
    cubeStepChainPoint (d := d) T t n (m + 1) =
      cubeFiberPoint
        (d := d)
        T
        (n + 1)
        ⟨m, hm⟩
        (cubeStepChainAnchor (d := d) T t n m hm)
        (TimePartition.clippedDyadicCeilPoint (2 * T) (n + 1) (Real.toNNReal (t.1 ⟨m, hm⟩ + T))) := by
  ext k
  let i : Fin d := ⟨m, hm⟩
  by_cases hk : k = i
  · subst hk
    -- Proof comment: on the varying coordinate, the successor chain point already uses the
    -- refined row value, which is exactly the refined fiber evaluation.
    simp [i, cubeStepChainPoint_apply, cubeFiberPoint_apply_same, cubeClippedDyadicApproxCoordinate,
      TimePartition.clippedDyadicCeilPoint, TimePartition.clippedDyadicPoint]
  · have hk' : k ≠ i := hk
    have hk_ne_val : k.1 ≠ m := by
      intro hkval
      apply hk
      exact Fin.ext hkval
    by_cases hlt : k.1 < m
    · -- Proof comment: coordinates strictly before `m` already use refined row values on both
      -- sides of the identification.
      calc
        (cubeStepChainPoint (d := d) T t n (m + 1) : EuclideanSpace ℝ (Fin d)) k
            = cubeClippedDyadicApproxCoordinate T (t.1 k) (n + 1) := by
                have hklt : k.1 < m + 1 := by omega
                simp [cubeStepChainPoint_apply, hklt]
        _ = ((TimePartition.clippedDyadicPoint (2 * T) (n + 1) (cubeDyadicApproxIndex T (t.1 k) (n + 1)) :
              NNReal) : ℝ) - T := by
              exact cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub
                (T := T) (x := t.1 k) (mem_euclideanClosedCube_iff.mp t.2 k) (n + 1)
        _ = (cubeFiberPoint
              (d := d)
              T
              (n + 1)
              i
              (cubeStepChainAnchor (d := d) T t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) (n + 1) (Real.toNNReal (t.1 i + T))) :
                EuclideanSpace ℝ (Fin d)) k := by
              symm
              rw [cubeFiberPoint_apply_ne (d := d) (T := T) (n := n + 1) (i := i) (j := k)
                (a := cubeStepChainAnchor (d := d) T t n m hm)
                (u := TimePartition.clippedDyadicCeilPoint (2 * T) (n + 1) (Real.toNNReal (t.1 i + T)))
                hk']
              simp [cubeStepChainAnchor, i, hlt]
    · -- Proof comment: coordinates strictly after `m` still use the coarse row, so the same
      -- doubled-index rewrite as above identifies them with the refined-row fiber anchor.
      calc
        (cubeStepChainPoint (d := d) T t n (m + 1) : EuclideanSpace ℝ (Fin d)) k
            = cubeClippedDyadicApproxCoordinate T (t.1 k) n := by
                have hnot : ¬ k.1 < m + 1 := by
                  omega
                simp [cubeStepChainPoint_apply, hnot]
        _ = ((TimePartition.clippedDyadicPoint (2 * T) n (cubeDyadicApproxIndex T (t.1 k) n) : NNReal) : ℝ) - T := by
              exact cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub
                (T := T) (x := t.1 k) (mem_euclideanClosedCube_iff.mp t.2 k) n
        _ = ((TimePartition.clippedDyadicPoint (2 * T) (n + 1) (2 * cubeDyadicApproxIndex T (t.1 k) n) :
              NNReal) : ℝ) - T := by
              rw [← TimePartition.clippedDyadicPoint_refine_even]
        _ = (cubeFiberPoint
              (d := d)
              T
              (n + 1)
              i
              (cubeStepChainAnchor (d := d) T t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) (n + 1) (Real.toNNReal (t.1 i + T))) :
                EuclideanSpace ℝ (Fin d)) k := by
              symm
              rw [cubeFiberPoint_apply_ne (d := d) (T := T) (n := n + 1) (i := i) (j := k)
                (a := cubeStepChainAnchor (d := d) T t n m hm)
                (u := TimePartition.clippedDyadicCeilPoint (2 * T) (n + 1) (Real.toNNReal (t.1 i + T)))
                hk']
              simp [cubeStepChainAnchor, i, hlt]

/-- One step of the row-step chain is bounded by the interval
good-row estimate on the corresponding refined coordinate fiber. -/
private lemma cubeStepChainPoint_step_le_of_rowGood
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    (T : ℝ≥0) (q : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (hm : m < d) (ω : Ω)
    (hgood : ω ∉ cubeDyadicRowBadEvent (d := d) X T q (n + 1)) :
    dist
        (X (cubeStepChainPoint (d := d) T t n (m + 1)).1 ω)
        (X (cubeStepChainPoint (d := d) T t n m).1 ω) ≤
      dyadicStepThreshold q (n + 1) := by
  let i : Fin d := ⟨m, hm⟩
  let u : ℝ≥0 := Real.toNNReal (t.1 i + T)
  have hu_nonneg : 0 ≤ t.1 i + T := by
    linarith [(mem_euclideanClosedCube_iff.mp t.2 i).1]
  have hu_le : u ≤ 2 * T := by
    dsimp [u]
    rw [Real.toNNReal_of_nonneg hu_nonneg]
    change t.1 i + T ≤ (2 : ℝ) * T
    linarith [(mem_euclideanClosedCube_iff.mp t.2 i).2]
  have hfiberGood :
      ω ∉ cubeDyadicFiberBadEvent (d := d) X T q (n + 1) i
        (cubeStepChainAnchor (d := d) T t n m hm) := by
    -- Proof comment: the cube row-bad event is the union of all fiber bad events, so a good cube
    -- row is good on this particular coordinate fiber.
    intro hbad
    have hrowBad : ω ∈ cubeDyadicRowBadEvent (d := d) X T q (n + 1) := by
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨cubeStepChainAnchor (d := d) T t n m hm, hbad⟩⟩
    exact hgood hrowBad
  have hinterval :
      dist
          (X
            (cubeFiberPoint
              (d := d)
              T
              (n + 1)
              i
              (cubeStepChainAnchor (d := d) T t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) (n + 1) u)).1 ω)
          (X
            (cubeFiberPoint
              (d := d)
              T
              (n + 1)
              i
              (cubeStepChainAnchor (d := d) T t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n u)).1 ω) ≤
        dyadicStepThreshold q (n + 1) := by
    exact intervalClippedDyadicApprox_step_le_of_rowGood
      (X := fun v ω ↦
        X
          (cubeFiberPoint
            (d := d)
            T
            (n + 1)
            i
            (cubeStepChainAnchor (d := d) T t n m hm)
            v).1 ω)
      (T := 2 * T)
      (q := q)
      (t := u)
      (n := n)
      hu_le
      hfiberGood
  -- Proof comment: rewrite the two fiber evaluations back to the neighboring chain points.
  rw [cubeStepChainPoint_eq_cubeFiberPoint_refined (d := d) T t n m hm,
    cubeStepChainPoint_eq_cubeFiberPoint_coarse (d := d) T t n m hm]
  simpa [i, u] using hinterval

/-- A good refined cube row controls the full jump between successive
cube dyadic approximants by summing the `d` coordinate-fiber increments. -/
private lemma cubeClippedDyadicApprox_step_le_of_rowGood
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    (T : ℝ≥0) (q : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) (n : ℕ) (ω : Ω)
    (hgood : ω ∉ cubeDyadicRowBadEvent (d := d) X T q (n + 1)) :
    dist
        (X (cubeClippedDyadicApprox (d := d) T t (n + 1)).1 ω)
        (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) ≤
      (d : ℝ) * dyadicStepThreshold q (n + 1) := by
  let f : ℕ → E := fun m ↦ X (cubeStepChainPoint (d := d) T t n m).1 ω
  have htel :
      dist (f 0) (f d) ≤
        ∑ m ∈ Finset.range d, dist (f m) (f (m + 1)) := by
    simpa [f] using dist_le_range_sum_dist (f := f) d
  have hsum :
      dist (f 0) (f d) ≤
        ∑ m ∈ Finset.range d, dyadicStepThreshold q (n + 1) := by
    refine le_trans htel ?_
    refine Finset.sum_le_sum ?_
    intro m hm
    simpa [f, dist_comm] using
      cubeStepChainPoint_step_le_of_rowGood
        (d := d) X T q t n m (Finset.mem_range.mp hm) ω hgood
  have hconst :
      ∑ m ∈ Finset.range d, dyadicStepThreshold q (n + 1) =
        (d : ℝ) * dyadicStepThreshold q (n + 1) := by
    simp
  -- Proof comment: the chain starts at the coarse row and ends at the refined row, so the
  -- polygon inequality over the `d` coordinate updates gives the full row-step bound.
  calc
    dist
        (X (cubeClippedDyadicApprox (d := d) T t (n + 1)).1 ω)
        (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
        =
      dist (f d) (f 0) := by
        simp [f, cubeStepChainPoint_zero, cubeStepChainPoint_all]
    _ = dist (f 0) (f d) := by rw [dist_comm]
    _ ≤ ∑ m ∈ Finset.range d, dyadicStepThreshold q (n + 1) := hsum
    _ = (d : ℝ) * dyadicStepThreshold q (n + 1) := hconst

/-- The same-row pair chain replaces the first `m` row-`n`
coordinates of `s` by those of `t` and leaves the remaining coordinates unchanged. -/
private noncomputable def cubePairChainPoint
    (T : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) :
    euclideanClosedCube d (T : ℝ) :=
  ⟨WithLp.toLp 2 fun i : Fin d =>
      if i.1 < m then
        cubeClippedDyadicApproxCoordinate T (t.1 i) n
      else
        cubeClippedDyadicApproxCoordinate T (s.1 i) n, by
    apply mem_euclideanClosedCube_iff.mpr
    intro i
    by_cases hi : i.1 < m
    · -- Proof comment: replaced coordinates use the row-`n` dyadic value from `t`, which still
      -- lies in the cube interval.
      simpa [hi] using
        cubeClippedDyadicApproxCoordinate_mem_Icc (T := T) (x := t.1 i) (n := n)
    · -- Proof comment: untouched coordinates retain the row-`n` dyadic value from `s`.
      simpa [hi] using
        cubeClippedDyadicApproxCoordinate_mem_Icc (T := T) (x := s.1 i) (n := n)⟩

/-- The coordinate formula for the same-row pair chain is just the
defining piecewise replacement. -/
private lemma cubePairChainPoint_apply
    (T : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (i : Fin d) :
    (cubePairChainPoint (d := d) T s t n m : EuclideanSpace ℝ (Fin d)) i =
      if i.1 < m then
        cubeClippedDyadicApproxCoordinate T (t.1 i) n
      else
        cubeClippedDyadicApproxCoordinate T (s.1 i) n := by
  simp [cubePairChainPoint]

/-- The same-row pair chain starts at the row-`n` approximant of
`s`. -/
private lemma cubePairChainPoint_zero
    (T : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (n : ℕ) :
    cubePairChainPoint (d := d) T s t n 0 = cubeClippedDyadicApprox (d := d) T s n := by
  ext i
  -- Proof comment: with `m = 0`, the chain has not yet switched any coordinate from `s` to `t`.
  simp [cubePairChainPoint_apply, cubeClippedDyadicApprox_apply]

/-- After replacing all `d` coordinates, the same-row pair chain lands
on the row-`n` approximant of `t`. -/
private lemma cubePairChainPoint_all
    (T : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (n : ℕ) :
    cubePairChainPoint (d := d) T s t n d = cubeClippedDyadicApprox (d := d) T t n := by
  ext i
  -- Proof comment: every coordinate has been replaced by the row-`n` value from `t`.
  have hi : i.1 < d := i.2
  simp [cubePairChainPoint_apply, cubeClippedDyadicApprox_apply, hi]

/-- The `m`-th same-row pair comparison is controlled by a row-`n`
coordinate fiber whose earlier coordinates use the row-`n` data of `t` and whose later
coordinates use the row-`n` data of `s`. -/
private noncomputable def cubePairChainAnchor
    (T : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (hm : m < d) :
    cubeFiberAnchor (d := d) T n ⟨m, hm⟩ :=
  fun j =>
    if hj : j.1.1 < m then
      ⟨cubeDyadicApproxIndex T (t.1 j.1) n, by
        exact lt_of_le_of_lt
          (cubeDyadicApproxIndex_le_cutoff (d := d) T t n j.1)
          (Nat.lt_succ_self _)⟩
    else
      ⟨cubeDyadicApproxIndex T (s.1 j.1) n, by
        exact lt_of_le_of_lt
          (cubeDyadicApproxIndex_le_cutoff (d := d) T s n j.1)
          (Nat.lt_succ_self _)⟩

/-- The `m`-th same-row pair chain point is the corresponding
row-`n` fiber point evaluated at the translated coordinate of `s`. -/
private lemma cubePairChainPoint_eq_cubeFiberPoint_source
    (T : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (hm : m < d) :
    cubePairChainPoint (d := d) T s t n m =
      cubeFiberPoint
        (d := d)
        T
        n
        ⟨m, hm⟩
        (cubePairChainAnchor (d := d) T s t n m hm)
        (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (s.1 ⟨m, hm⟩ + T))) := by
  ext k
  let i : Fin d := ⟨m, hm⟩
  by_cases hk : k = i
  · subst hk
    -- Proof comment: on the varying coordinate, the pair chain still uses the source coordinate,
    -- which is exactly the translated row-`n` fiber parameter.
    simp [i, cubePairChainPoint_apply, cubeFiberPoint_apply_same, cubeClippedDyadicApproxCoordinate,
      TimePartition.clippedDyadicCeilPoint, TimePartition.clippedDyadicPoint]
  · have hk' : k ≠ i := hk
    by_cases hlt : k.1 < m
    · -- Proof comment: before the varying coordinate, the anchor stores the row-`n` dyadic data
      -- from `t`, which is exactly what the pair chain already uses.
      calc
        (cubePairChainPoint (d := d) T s t n m : EuclideanSpace ℝ (Fin d)) k
            = cubeClippedDyadicApproxCoordinate T (t.1 k) n := by
                simp [cubePairChainPoint_apply, hlt]
        _ = ((TimePartition.clippedDyadicPoint (2 * T) n (cubeDyadicApproxIndex T (t.1 k) n) :
              NNReal) : ℝ) - T := by
              exact cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub
                (T := T) (x := t.1 k) (mem_euclideanClosedCube_iff.mp t.2 k) n
        _ = (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (s.1 i + T))) :
                EuclideanSpace ℝ (Fin d)) k := by
              symm
              rw [cubeFiberPoint_apply_ne (d := d) (T := T) (n := n) (i := i) (j := k)
                (a := cubePairChainAnchor (d := d) T s t n m hm)
                (u := TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (s.1 i + T)))
                hk']
              simp [cubePairChainAnchor, i, hlt]
    · -- Proof comment: after the varying coordinate, the anchor keeps the row-`n` dyadic data
      -- from `s`, matching the unchanged coordinates of the pair chain.
      calc
        (cubePairChainPoint (d := d) T s t n m : EuclideanSpace ℝ (Fin d)) k
            = cubeClippedDyadicApproxCoordinate T (s.1 k) n := by
                simp [cubePairChainPoint_apply, hlt]
        _ = ((TimePartition.clippedDyadicPoint (2 * T) n (cubeDyadicApproxIndex T (s.1 k) n) :
              NNReal) : ℝ) - T := by
              exact cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub
                (T := T) (x := s.1 k) (mem_euclideanClosedCube_iff.mp s.2 k) n
        _ = (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (s.1 i + T))) :
                EuclideanSpace ℝ (Fin d)) k := by
              symm
              rw [cubeFiberPoint_apply_ne (d := d) (T := T) (n := n) (i := i) (j := k)
                (a := cubePairChainAnchor (d := d) T s t n m hm)
                (u := TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (s.1 i + T)))
                hk']
              simp [cubePairChainAnchor, i, hlt]

/-- The next same-row pair chain point is the same row-`n` fiber
point evaluated at the translated coordinate of `t`. -/
private lemma cubePairChainPoint_eq_cubeFiberPoint_target
    (T : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (hm : m < d) :
    cubePairChainPoint (d := d) T s t n (m + 1) =
      cubeFiberPoint
        (d := d)
        T
        n
        ⟨m, hm⟩
        (cubePairChainAnchor (d := d) T s t n m hm)
        (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 ⟨m, hm⟩ + T))) := by
  ext k
  let i : Fin d := ⟨m, hm⟩
  by_cases hk : k = i
  · subst hk
    -- Proof comment: on the varying coordinate, the successor pair-chain point has switched to
    -- the target coordinate, which is exactly the translated fiber parameter.
    simp [i, cubePairChainPoint_apply, cubeFiberPoint_apply_same, cubeClippedDyadicApproxCoordinate,
      TimePartition.clippedDyadicCeilPoint, TimePartition.clippedDyadicPoint]
  · have hk' : k ≠ i := hk
    have hk_ne_val : k.1 ≠ m := by
      intro hkval
      apply hk
      exact Fin.ext hkval
    by_cases hlt : k.1 < m
    · -- Proof comment: coordinates before the varying slot already use the target row-`n` data
      -- on both sides of the identification.
      calc
        (cubePairChainPoint (d := d) T s t n (m + 1) : EuclideanSpace ℝ (Fin d)) k
            = cubeClippedDyadicApproxCoordinate T (t.1 k) n := by
                have hklt : k.1 < m + 1 := by omega
                simp [cubePairChainPoint_apply, hklt]
        _ = ((TimePartition.clippedDyadicPoint (2 * T) n (cubeDyadicApproxIndex T (t.1 k) n) :
              NNReal) : ℝ) - T := by
              exact cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub
                (T := T) (x := t.1 k) (mem_euclideanClosedCube_iff.mp t.2 k) n
        _ = (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 i + T))) :
                EuclideanSpace ℝ (Fin d)) k := by
              symm
              rw [cubeFiberPoint_apply_ne (d := d) (T := T) (n := n) (i := i) (j := k)
                (a := cubePairChainAnchor (d := d) T s t n m hm)
                (u := TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 i + T)))
                hk']
              simp [cubePairChainAnchor, i, hlt]
    · -- Proof comment: after the varying slot, the successor pair-chain point still uses the
      -- source row-`n` data, which is exactly what the fixed anchor stores there.
      calc
        (cubePairChainPoint (d := d) T s t n (m + 1) : EuclideanSpace ℝ (Fin d)) k
            = cubeClippedDyadicApproxCoordinate T (s.1 k) n := by
                have hnot : ¬ k.1 < m + 1 := by
                  omega
                simp [cubePairChainPoint_apply, hnot]
        _ = ((TimePartition.clippedDyadicPoint (2 * T) n (cubeDyadicApproxIndex T (s.1 k) n) :
              NNReal) : ℝ) - T := by
              exact cubeClippedDyadicApproxCoordinate_eq_dyadicPointUpTo_sub
                (T := T) (x := s.1 k) (mem_euclideanClosedCube_iff.mp s.2 k) n
        _ = (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 i + T))) :
                EuclideanSpace ℝ (Fin d)) k := by
              symm
              rw [cubeFiberPoint_apply_ne (d := d) (T := T) (n := n) (i := i) (j := k)
                (a := cubePairChainAnchor (d := d) T s t n m hm)
                (u := TimePartition.clippedDyadicCeilPoint (2 * T) n (Real.toNNReal (t.1 i + T)))
                hk']
              simp [cubePairChainAnchor, i, hlt]

/-- Translating one cube coordinate into `[0, 2T]` does not enlarge
its distance beyond the ambient cube distance. -/
private lemma dist_translatedCubeCoordinate_le_dist
    (T : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (i : Fin d) :
    dist (Real.toNNReal (s.1 i + T)) (Real.toNNReal (t.1 i + T)) ≤ dist s t := by
  have hcoord :
      dist (s.1 i) (t.1 i) ≤
        dist ((s : euclideanClosedCube d (T : ℝ)) : EuclideanSpace ℝ (Fin d))
          ((t : euclideanClosedCube d (T : ℝ)) : EuclideanSpace ℝ (Fin d)) := by
    simpa [dist_eq_norm, sub_eq_add_neg, Real.norm_eq_abs] using
      PiLp.norm_apply_le (s.1 - t.1) i
  have htranslated :
      dist (s.1 i + T) (t.1 i + T) ≤ dist s t := by
    calc
      dist (s.1 i + T) (t.1 i + T) = dist (s.1 i) (t.1 i) := by
        simp [add_comm]
      _ ≤ dist s t := hcoord
  have htoNNReal :
      dist (Real.toNNReal (s.1 i + T)) (Real.toNNReal (t.1 i + T)) ≤
        dist (s.1 i + T) (t.1 i + T) := by
    simpa using (Real.lipschitzWith_toNNReal.dist_le_mul (s.1 i + T) (t.1 i + T))
  -- Proof comment: translating a coordinate by `+T` preserves its real distance, and the
  -- `toNNReal` projection cannot increase distance.
  exact le_trans htoNNReal htranslated

/-- One same-row pair-chain step is bounded by the interval good-row
estimate on the corresponding row-`n` coordinate fiber. -/
private lemma cubePairChainPoint_step_le_of_rowGood_of_dist_le
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    (T : ℝ≥0) (q : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (n m : ℕ) (hm : m < d) (ω : Ω)
    (hclose : dist s t ≤ (1 : ℝ) / (2 : ℝ) ^ n)
    (hgood : ω ∉ cubeDyadicRowBadEvent (d := d) X T q n) :
    dist
        (X (cubePairChainPoint (d := d) T s t n (m + 1)).1 ω)
        (X (cubePairChainPoint (d := d) T s t n m).1 ω) ≤
      dyadicStepThreshold q n := by
  let i : Fin d := ⟨m, hm⟩
  let us : ℝ≥0 := Real.toNNReal (s.1 i + T)
  let ut : ℝ≥0 := Real.toNNReal (t.1 i + T)
  have hus_nonneg : 0 ≤ s.1 i + T := by
    linarith [(mem_euclideanClosedCube_iff.mp s.2 i).1]
  have hut_nonneg : 0 ≤ t.1 i + T := by
    linarith [(mem_euclideanClosedCube_iff.mp t.2 i).1]
  have hus_le : us ≤ 2 * T := by
    dsimp [us]
    rw [Real.toNNReal_of_nonneg hus_nonneg]
    change s.1 i + T ≤ (2 : ℝ) * T
    linarith [(mem_euclideanClosedCube_iff.mp s.2 i).2]
  have hut_le : ut ≤ 2 * T := by
    dsimp [ut]
    rw [Real.toNNReal_of_nonneg hut_nonneg]
    change t.1 i + T ≤ (2 : ℝ) * T
    linarith [(mem_euclideanClosedCube_iff.mp t.2 i).2]
  have hcoord_close :
      dist us ut ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
    exact le_trans (dist_translatedCubeCoordinate_le_dist (d := d) T s t i) hclose
  have hfiberGood :
      ω ∉ cubeDyadicFiberBadEvent (d := d) X T q n i
        (cubePairChainAnchor (d := d) T s t n m hm) := by
    -- Proof comment: a good cube row is good on every fixed coordinate fiber appearing in that
    -- row.
    intro hbad
    have hrowBad : ω ∈ cubeDyadicRowBadEvent (d := d) X T q n := by
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨cubePairChainAnchor (d := d) T s t n m hm, hbad⟩⟩
    exact hgood hrowBad
  by_cases hst : us ≤ ut
  · have hinterval :
      dist
          (X
            (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n ut)).1 ω)
          (X
            (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n us)).1 ω) ≤
        dyadicStepThreshold q n := by
      exact intervalClippedDyadicApprox_pair_le_of_rowGood_of_dist_le
        (X := fun u ω ↦
          X
            (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              u).1 ω)
        (T := 2 * T)
        (q := q)
        (s := us)
        (t := ut)
        (n := n)
        hus_le
        hut_le
        hst
        hcoord_close
        hfiberGood
    -- Proof comment: the ordered interval estimate now matches the pair-chain step after the two
    -- fiber identifications.
    rw [cubePairChainPoint_eq_cubeFiberPoint_target (d := d) T s t n m hm,
      cubePairChainPoint_eq_cubeFiberPoint_source (d := d) T s t n m hm]
    simpa [i, us, ut] using hinterval
  · have hts : ut ≤ us := le_of_not_ge hst
    have hinterval :
      dist
          (X
            (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n us)).1 ω)
          (X
            (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              (TimePartition.clippedDyadicCeilPoint (2 * T) n ut)).1 ω) ≤
        dyadicStepThreshold q n := by
      exact intervalClippedDyadicApprox_pair_le_of_rowGood_of_dist_le
        (X := fun u ω ↦
          X
            (cubeFiberPoint
              (d := d)
              T
              n
              i
              (cubePairChainAnchor (d := d) T s t n m hm)
              u).1 ω)
        (T := 2 * T)
        (q := q)
        (s := ut)
        (t := us)
        (n := n)
        hut_le
        hus_le
        hts
        (by simpa [dist_comm] using hcoord_close)
        hfiberGood
    have hinterval' :
        dist
            (X
              (cubeFiberPoint
                (d := d)
                T
                n
                i
                (cubePairChainAnchor (d := d) T s t n m hm)
                (TimePartition.clippedDyadicCeilPoint (2 * T) n ut)).1 ω)
            (X
              (cubeFiberPoint
                (d := d)
                T
                n
                i
                (cubePairChainAnchor (d := d) T s t n m hm)
                (TimePartition.clippedDyadicCeilPoint (2 * T) n us)).1 ω) ≤
          dyadicStepThreshold q n := by
      simpa [dist_comm] using hinterval
    -- Proof comment: in the reversed-coordinate case, use symmetry of distance after applying the
    -- interval pair estimate in the ordered direction.
    rw [cubePairChainPoint_eq_cubeFiberPoint_target (d := d) T s t n m hm,
      cubePairChainPoint_eq_cubeFiberPoint_source (d := d) T s t n m hm]
    simpa [i, us, ut] using hinterval'

/-- A good row controls the full same-row gap between two cube
dyadic approximants once the original cube points are within one dyadic mesh. -/
private lemma cubeClippedDyadicApprox_pair_le_of_rowGood_of_dist_le
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    (T : ℝ≥0) (q : ℝ≥0) (s t : euclideanClosedCube d (T : ℝ)) (n : ℕ) (ω : Ω)
    (hclose : dist s t ≤ (1 : ℝ) / (2 : ℝ) ^ n)
    (hgood : ω ∉ cubeDyadicRowBadEvent (d := d) X T q n) :
    dist
        (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
        (X (cubeClippedDyadicApprox (d := d) T s n).1 ω) ≤
      (d : ℝ) * dyadicStepThreshold q n := by
  let f : ℕ → E := fun m ↦ X (cubePairChainPoint (d := d) T s t n m).1 ω
  have htel :
      dist (f 0) (f d) ≤
        ∑ m ∈ Finset.range d, dist (f m) (f (m + 1)) := by
    simpa [f] using dist_le_range_sum_dist (f := f) d
  have hsum :
      dist (f 0) (f d) ≤
        ∑ m ∈ Finset.range d, dyadicStepThreshold q n := by
    refine le_trans htel ?_
    refine Finset.sum_le_sum ?_
    intro m hm
    simpa [f, dist_comm] using
      cubePairChainPoint_step_le_of_rowGood_of_dist_le
        (d := d) X T q s t n m (Finset.mem_range.mp hm) ω hclose hgood
  have hconst :
      ∑ m ∈ Finset.range d, dyadicStepThreshold q n =
        (d : ℝ) * dyadicStepThreshold q n := by
    simp
  -- Proof comment: the pair chain starts at the row-`n` approximant of `s` and ends at that of
  -- `t`, so summing the coordinate-fiber pair estimates gives the full same-row bound.
  calc
    dist
        (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
        (X (cubeClippedDyadicApprox (d := d) T s n).1 ω)
        =
      dist (f d) (f 0) := by
        simp [f, cubePairChainPoint_zero, cubePairChainPoint_all]
    _ = dist (f 0) (f d) := by rw [dist_comm]
    _ ≤ ∑ m ∈ Finset.range d, dyadicStepThreshold q n := hsum
    _ = (d : ℝ) * dyadicStepThreshold q n := hconst

/-- The cube dyadic approximants converge back to the
original cube point in the ambient Euclidean space. -/
private lemma tendsto_cubeClippedDyadicApprox_val
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) :
    Filter.Tendsto
      (fun n ↦ (cubeClippedDyadicApprox (d := d) T t n : EuclideanSpace ℝ (Fin d)))
      Filter.atTop
      (nhds (t : EuclideanSpace ℝ (Fin d))) := by
  have hpi :
      Filter.Tendsto
        (fun n : ℕ ↦ fun i : Fin d =>
          (cubeClippedDyadicApprox (d := d) T t n : EuclideanSpace ℝ (Fin d)) i)
        Filter.atTop
        (nhds fun i : Fin d => (t : EuclideanSpace ℝ (Fin d)) i) := by
    refine (tendsto_pi_nhds).2 ?_
    intro i
    -- Proof comment: on each coordinate, the translated interval dyadic approximation converges
    -- back to the original coordinate, and finite products are detected coordinatewise.
    simpa [cubeClippedDyadicApprox_apply] using
      tendsto_cubeClippedDyadicApproxCoordinate (T := T) (x := t.1 i) (mem_euclideanClosedCube_iff.mp t.2 i)
  have htoLp :
      Filter.Tendsto
        (fun n : ℕ ↦ WithLp.toLp (2 : ℝ≥0∞) fun i : Fin d =>
          (cubeClippedDyadicApprox (d := d) T t n : EuclideanSpace ℝ (Fin d)) i)
        Filter.atTop
        (nhds (WithLp.toLp (2 : ℝ≥0∞) fun i : Fin d =>
          (t : EuclideanSpace ℝ (Fin d)) i)) := by
    exact
      (PiLp.continuous_toLp (p := (2 : ℝ≥0∞)) (β := fun _ : Fin d => ℝ)).continuousAt.tendsto.comp
        hpi
  simpa using htoLp

/-- The cube dyadic approximants also converge on the
closed-cube subtype itself. -/
private lemma tendsto_cubeClippedDyadicApprox
    (T : ℝ≥0) (t : euclideanClosedCube d (T : ℝ)) :
    Filter.Tendsto (cubeClippedDyadicApprox (d := d) T t) Filter.atTop (nhds t) := by
  -- Proof comment: the cube subtype inherits its topology from the ambient Euclidean space, so
  -- the subtype convergence is exactly the ambient convergence of the coerced approximants.
  exact (tendsto_subtype_rng (x := t)).2 (tendsto_cubeClippedDyadicApprox_val (d := d) T t)

/-- For one fixed cube point, the cube Kolmogorov estimate and
Markov's inequality control the distance between the process at that point and at its
dyadic cube approximants. -/
private lemma measureReal_cubeClippedDyadicApprox_dist_gt_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {α β T C : ℝ≥0}
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C)
    (t : euclideanClosedCube d (T : ℝ)) {ε : ℝ}
    (hε : 0 < ε) (n : ℕ) :
    μ.real {ω | ε < dist (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) (X t.1 ω)} ≤
      C *
          dist
            ((cubeClippedDyadicApprox (d := d) T t n : euclideanClosedCube d (T : ℝ)) :
              EuclideanSpace ℝ (Fin d))
            (t : EuclideanSpace ℝ (Fin d)) ^
            (((d : ℝ≥0) : ℝ) + β) /
        ε ^ (α : ℝ) := by
  let approx : euclideanClosedCube d (T : ℝ) := cubeClippedDyadicApprox (d := d) T t n
  have hαpos : 0 < (α : ℝ) := hC.p_pos
  have hq_nonneg : 0 ≤ (((d : ℝ≥0) : ℝ) + β) := by
    change 0 ≤ ((((d : ℝ≥0) + β : ℝ≥0) : ℝ))
    exact le_of_lt hC.q_pos
  have hM_nonneg :
      0 ≤
        C *
          dist (approx : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) ^
            (((d : ℝ≥0) : ℝ) + β) := by
    positivity
  have hmeas :
      AEMeasurable (fun ω ↦ edist (X approx.1 ω) (X t.1 ω) ^ (α : ℝ)) μ := by
    -- Proof comment: the cube Kolmogorov hypothesis already gives measurability of every
    -- fixed increment on the cube subtype, so the powered distance is also a.e. measurable.
    exact ((hC.measurable_edist (s := approx) (t := t)).aemeasurable).pow_const (α : ℝ)
  have hlintegral :
      ∫⁻ ω, edist (X approx.1 ω) (X t.1 ω) ^ (α : ℝ) ∂μ ≤
        ENNReal.ofReal
          (C *
            dist (approx : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) ^
              (((d : ℝ≥0) : ℝ) + β)) := by
    -- Proof comment: apply the cube increment estimate to the approximant and the target,
    -- then rewrite the ambient `edist` power into a real-valued bound for Markov's inequality.
    calc
      ∫⁻ ω, edist (X approx.1 ω) (X t.1 ω) ^ (α : ℝ) ∂μ ≤
          (C : ℝ≥0∞) *
            edist (approx : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) ^
              (((d : ℝ≥0) : ℝ) + β) := by
        simpa [approx] using hC.increment_lintegral_le (s := t.1) (t := approx.1) t.2 approx.2
      _ =
          (C : ℝ≥0∞) *
            ENNReal.ofReal
              (dist (approx : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) ^
                (((d : ℝ≥0) : ℝ) + β)) := by
            rw [edist_dist,
              ENNReal.ofReal_rpow_of_nonneg
                (dist_nonneg : 0 ≤
                  dist (approx : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)))
                hq_nonneg]
      _ =
          ENNReal.ofReal
            (C *
              dist (approx : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)) ^
                (((d : ℝ≥0) : ℝ) + β)) := by
            simp [ENNReal.ofReal_mul]
  -- Proof comment: the fixed-time cube approximant estimate is now exactly the abstract
  -- distance-tail bound from `MeasureTheory.measureReal_dist_gt_le_of_lintegral_edist_rpow_le`.
  simpa [approx] using
    MeasureTheory.measureReal_dist_gt_le_of_lintegral_edist_rpow_le
      (μ := μ)
      (Y := fun ω ↦ X approx.1 ω)
      (Z := fun ω ↦ X t.1 ω)
      (hα := hαpos)
      (hδ := hε)
      (hM := hM_nonneg)
      hmeas
      hlintegral

/-- For one fixed cube point, the dyadic cube
approximants converge in measure to the original process value. -/
private lemma tendstoInMeasure_cubeClippedDyadicApprox_to_original
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {α β T C : ℝ≥0}
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C)
    (t : euclideanClosedCube d (T : ℝ)) :
    TendstoInMeasure μ
      (fun n ω ↦ X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
      Filter.atTop
      (fun ω ↦ X t.1 ω) := by
  refine (MeasureTheory.tendstoInMeasure_iff_measureReal_dist).2 ?_
  intro ε hε
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := by
    dsimp [ε']
    positivity
  have hpointwise :
      ∀ n : ℕ,
        μ.real {ω | ε ≤ dist (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) (X t.1 ω)} ≤
          C *
            dist
              ((cubeClippedDyadicApprox (d := d) T t n : euclideanClosedCube d (T : ℝ)) :
                EuclideanSpace ℝ (Fin d))
              (t : EuclideanSpace ℝ (Fin d)) ^
              (((d : ℝ≥0) : ℝ) + β) /
            ε' ^ (α : ℝ) := by
    intro n
    have hsubset :
        {ω | ε ≤ dist (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) (X t.1 ω)} ⊆
          {ω | ε' < dist (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) (X t.1 ω)} := by
      intro ω hω
      dsimp [ε'] at *
      linarith
    -- Proof comment: shrink the threshold from `ε` to `ε / 2` so the strict-tail Markov estimate
    -- applies, then reuse the fixed-time cube approximation bound.
    calc
      μ.real {ω | ε ≤ dist (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) (X t.1 ω)}
          ≤
            μ.real {ω | ε' < dist (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) (X t.1 ω)} :=
        MeasureTheory.measureReal_mono hsubset
      _ ≤
          C *
            dist
              ((cubeClippedDyadicApprox (d := d) T t n : euclideanClosedCube d (T : ℝ)) :
                EuclideanSpace ℝ (Fin d))
              (t : EuclideanSpace ℝ (Fin d)) ^
              (((d : ℝ≥0) : ℝ) + β) /
            ε' ^ (α : ℝ) :=
        measureReal_cubeClippedDyadicApprox_dist_gt_le
          (d := d) (μ := μ) (X := X) (α := α) (β := β) (T := T) (C := C) hC t hε' n
  have hdist :
      Filter.Tendsto
        (fun n ↦
          dist
            ((cubeClippedDyadicApprox (d := d) T t n : euclideanClosedCube d (T : ℝ)) :
              EuclideanSpace ℝ (Fin d))
            (t : EuclideanSpace ℝ (Fin d)))
        Filter.atTop
        (nhds 0) := by
    have hdist' :
        Filter.Tendsto
          (fun n ↦
            dist
              ((cubeClippedDyadicApprox (d := d) T t n : euclideanClosedCube d (T : ℝ)) :
                EuclideanSpace ℝ (Fin d))
              (t : EuclideanSpace ℝ (Fin d)))
          Filter.atTop
          (nhds
            (dist (t : EuclideanSpace ℝ (Fin d)) (t : EuclideanSpace ℝ (Fin d)))) := by
      exact (tendsto_cubeClippedDyadicApprox_val (d := d) T t).dist tendsto_const_nhds
    simpa using hdist'
  have hq_pos : 0 < (((d : ℝ≥0) : ℝ) + β) := by
    change 0 < ((((d : ℝ≥0) + β : ℝ≥0) : ℝ))
    exact hC.q_pos
  have hpow :
      Filter.Tendsto
        (fun n ↦
          dist
            ((cubeClippedDyadicApprox (d := d) T t n : euclideanClosedCube d (T : ℝ)) :
              EuclideanSpace ℝ (Fin d))
            (t : EuclideanSpace ℝ (Fin d)) ^
            (((d : ℝ≥0) : ℝ) + β))
        Filter.atTop
        (nhds 0) := by
    -- Proof comment: once the ambient cube mesh tends to `0`, the positive Kolmogorov exponent
    -- preserves that convergence after applying the real power.
    have hpow' :
        Filter.Tendsto
          (fun n ↦
            dist
              ((cubeClippedDyadicApprox (d := d) T t n : euclideanClosedCube d (T : ℝ)) :
                EuclideanSpace ℝ (Fin d))
              (t : EuclideanSpace ℝ (Fin d)) ^
              (((d : ℝ≥0) : ℝ) + β))
          Filter.atTop
          (nhds ((0 : ℝ) ^ ((((d : ℝ≥0) + β : ℝ≥0) : ℝ)))) :=
      hdist.rpow_const (Or.inr hq_pos.le)
    convert hpow' using 2
    exact (Real.zero_rpow hq_pos.ne').symm
  have hupper :
      Filter.Tendsto
        (fun n ↦
          C *
            dist
              ((cubeClippedDyadicApprox (d := d) T t n : euclideanClosedCube d (T : ℝ)) :
                EuclideanSpace ℝ (Fin d))
              (t : EuclideanSpace ℝ (Fin d)) ^
              (((d : ℝ≥0) : ℝ) + β) /
            ε' ^ (α : ℝ))
        Filter.atTop
        (nhds 0) := by
    -- Proof comment: the Markov upper bound is a constant multiple of the vanishing mesh power.
    have hupper' :
        Filter.Tendsto
          (fun n ↦
            (C / ε' ^ (α : ℝ)) *
              dist
                ((cubeClippedDyadicApprox (d := d) T t n : euclideanClosedCube d (T : ℝ)) :
                  EuclideanSpace ℝ (Fin d))
                (t : EuclideanSpace ℝ (Fin d)) ^
                (((d : ℝ≥0) : ℝ) + β))
          Filter.atTop
          (nhds 0) := by
      simpa [zero_mul] using
        (tendsto_const_nhds :
          Filter.Tendsto (fun _ : ℕ ↦ C / ε' ^ (α : ℝ)) Filter.atTop
            (nhds (C / ε' ^ (α : ℝ)))).mul hpow
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hupper'
  exact
    squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg)
      (Filter.Eventually.of_forall hpointwise)
      hupper

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- Almost-sure convergence of a metric-valued dyadic extension
identifies it with the original process once the same approximants also converge in measure to the
original path value. -/
private lemma aeEq_original_of_metricDyadicExtension
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Type*}
    {X Y : S → Ω → E} {t : S} {d : ℕ → S}
    (hd_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ X (d n) ω) μ)
    (hd_ae :
      ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ X (d n) ω) Filter.atTop (nhds (Y t ω)))
    (hd_measure :
      TendstoInMeasure μ (fun n ω ↦ X (d n) ω) Filter.atTop (fun ω ↦ X t ω)) :
    X t =ᵐ[μ] Y t := by
  -- Proof comment: convergence almost everywhere upgrades to convergence in measure, and the
  -- limit in measure is unique up to almost-everywhere equality.
  have hY_measure :
      TendstoInMeasure μ (fun n ω ↦ X (d n) ω) Filter.atTop (fun ω ↦ Y t ω) :=
    MeasureTheory.tendstoInMeasure_of_tendsto_ae hd_meas hd_ae
  simpa using MeasureTheory.tendstoInMeasure_ae_unique hd_measure hY_measure

/-- If all cube rows from `N` onward are good at `ω`, then the
shifted cube dyadic approximants have geometric one-step decay. -/
private lemma cubeClippedDyadicApprox_step_le_geometric_of_rowGoodFrom
    {X : EuclideanSpace ℝ (Fin d) → Ω → E} {T q : ℝ≥0} {ω : Ω} {N : ℕ}
    {t : euclideanClosedCube d (T : ℝ)}
    (_hq0 : 0 < q)
    (hrows : ∀ n ≥ N, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n) :
    ∀ n : ℕ,
      dist
          (X (cubeClippedDyadicApprox (d := d) T t (n + N + 1)).1 ω)
          (X (cubeClippedDyadicApprox (d := d) T t (n + N)).1 ω) ≤
        ((d : ℝ) * ((2 : ℝ) ^ (-(q : ℝ))) ^ (N + 1)) *
          ((2 : ℝ) ^ (-(q : ℝ))) ^ n := by
  intro n
  have hgood : ω ∉ cubeDyadicRowBadEvent (d := d) X T q (n + N + 1) := by
    exact hrows (n + N + 1) (by omega)
  have hstep :=
    cubeClippedDyadicApprox_step_le_of_rowGood
      (d := d) X T q t (n + N) ω hgood
  have hpow :
      (d : ℝ) * dyadicStepThreshold q (n + N + 1) =
        ((d : ℝ) * ((2 : ℝ) ^ (-(q : ℝ))) ^ (N + 1)) *
          ((2 : ℝ) ^ (-(q : ℝ))) ^ n := by
    rw [dyadicStepThreshold_eq_geomRatio_pow]
    have hadd : n + N + 1 = (N + 1) + n := by omega
    rw [hadd, pow_add]
    ring
  -- Proof comment: the row-good step estimate is exactly the geometric decay needed for the
  -- Cauchy criterion once the row index is shifted by `N`.
  rw [hpow] at hstep
  simpa [Nat.add_assoc, dist_comm] using hstep

/-- Good cube rows from `N` onward force the shifted dyadic
approximants to be Cauchy. -/
private lemma cauchySeq_cubeClippedDyadicApprox_of_rowGoodFrom
    {X : EuclideanSpace ℝ (Fin d) → Ω → E} {T q : ℝ≥0} {ω : Ω} {N : ℕ}
    {t : euclideanClosedCube d (T : ℝ)}
    (hq0 : 0 < q)
    (hrows : ∀ n ≥ N, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n) :
    CauchySeq (fun n ↦ X (cubeClippedDyadicApprox (d := d) T t (n + N)).1 ω) := by
  let r : ℝ := (2 : ℝ) ^ (-(q : ℝ))
  have hq_real : 0 < (q : ℝ) := by
    exact_mod_cast hq0
  have hr : r < 1 := by
    -- Proof comment: the geometric ratio is `2^{-q}`, strictly below `1` because `q > 0`.
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2 : ℝ)) (by linarith)
  -- Proof comment: apply the geometric Cauchy criterion to the shifted approximant sequence.
  exact
    cauchySeq_of_le_geometric
      (f := fun n ↦ X (cubeClippedDyadicApprox (d := d) T t (n + N)).1 ω)
      (r := r)
      (C := (d : ℝ) * r ^ (N + 1))
      hr
      (by
        intro n
        have hadd : n + N + 1 = n + 1 + N := by omega
        simpa [r, hadd, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
          mul_assoc, mul_left_comm, mul_comm, dist_comm] using
          cubeClippedDyadicApprox_step_le_geometric_of_rowGoodFrom
            (d := d) (X := X) (T := T) (q := q) (ω := ω) (N := N) (t := t)
            hq0 hrows n)

/-- Package the good-row cube limit by choosing the limit of the
shifted Cauchy sequence of dyadic approximants. -/
private noncomputable def cubeGoodRowLimitPath
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    (T q : ℝ≥0) (hq0 : 0 < q) (ω : Ω) (N : ℕ)
    (hrows : ∀ n ≥ N, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n)
    (t : euclideanClosedCube d (T : ℝ)) : E :=
  Classical.choose <|
    cauchySeq_tendsto_of_complete <|
      cauchySeq_cubeClippedDyadicApprox_of_rowGoodFrom
        (d := d) (X := X) (T := T) (q := q) (ω := ω) (N := N) (t := t)
        hq0 hrows

/-- The shifted cube dyadic approximants converge to the
good-row limit path. -/
private lemma tendsto_cubeGoodRowLimitPath_of_rowGoodFrom
    {X : EuclideanSpace ℝ (Fin d) → Ω → E} {T q : ℝ≥0} {ω : Ω} {N : ℕ}
    {t : euclideanClosedCube d (T : ℝ)}
    (hq0 : 0 < q)
    (hrows : ∀ n ≥ N, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n) :
    Filter.Tendsto
      (fun n ↦ X (cubeClippedDyadicApprox (d := d) T t (n + N)).1 ω)
      Filter.atTop
      (nhds (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)) := by
  -- Proof comment: the limit path was defined by choosing the limit of this shifted Cauchy
  -- sequence, so the convergence proof is exactly the witness returned by completeness.
  simpa [cubeGoodRowLimitPath] using
    (Classical.choose_spec <|
      cauchySeq_tendsto_of_complete <|
        cauchySeq_cubeClippedDyadicApprox_of_rowGoodFrom
          (d := d) (X := X) (T := T) (q := q) (ω := ω) (N := N) (t := t)
          hq0 hrows)

/-- Once the cube rows are good from `N` onward, every later dyadic
approximant stays within the geometric tail of the chosen good-row limit path. -/
private lemma dist_cubeClippedDyadicApprox_cubeGoodRowLimitPath_le_of_rowGoodFrom
    {X : EuclideanSpace ℝ (Fin d) → Ω → E} {T q : ℝ≥0} {ω : Ω} {N : ℕ}
    {t : euclideanClosedCube d (T : ℝ)}
    (hq0 : 0 < q)
    (hrows : ∀ n ≥ N, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n)
    {n : ℕ} (hn : N ≤ n) :
    dist
        (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
        (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) ≤
      (d : ℝ) * ((2 : ℝ) ^ (-(q : ℝ))) ^ (n + 1) /
        (1 - (2 : ℝ) ^ (-(q : ℝ))) := by
  let r : ℝ := (2 : ℝ) ^ (-(q : ℝ))
  have hq_real : 0 < (q : ℝ) := by
    exact_mod_cast hq0
  have hr : r < 1 := by
    -- Proof comment: the good-row geometric ratio `2^{-q}` lies strictly below `1`.
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2 : ℝ)) (by linarith)
  let f : ℕ → E := fun m ↦ X (cubeClippedDyadicApprox (d := d) T t (m + N)).1 ω
  have hstep :
      ∀ m : ℕ, dist (f m) (f (m + 1)) ≤ ((d : ℝ) * r ^ (N + 1)) * r ^ m := by
    -- Proof comment: the shifted sequence inherits the geometric step estimate from the row-good
    -- hypothesis.
    intro m
    simpa [f, r, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
      mul_assoc, mul_left_comm, mul_comm, dist_comm] using
      cubeClippedDyadicApprox_step_le_geometric_of_rowGoodFrom
        (d := d) (X := X) (T := T) (q := q) (ω := ω) (N := N) (t := t) hq0 hrows m
  have hlim :
      Filter.Tendsto f Filter.atTop
        (nhds (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)) := by
    -- Proof comment: this is the defining convergence of the chosen good-row limit path.
    simpa [f] using
      tendsto_cubeGoodRowLimitPath_of_rowGoodFrom
        (d := d) (X := X) (T := T) (q := q) (ω := ω) (N := N) (t := t) hq0 hrows
  have hshift :
      dist
          (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
          (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) ≤
        ((d : ℝ) * r ^ (N + 1)) * r ^ (n - N) / (1 - r) := by
    -- Proof comment: apply the standard geometric tail estimate at the shifted index `n - N`.
    simpa [f, Nat.sub_add_cancel hn] using
      dist_le_of_le_geometric_of_tendsto
        (f := f)
        (r := r)
        (C := (d : ℝ) * r ^ (N + 1))
        hr
        hstep
        hlim
        (n - N)
  have hpow' : r ^ (N + 1) * r ^ (n - N) = r ^ (n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow : ((d : ℝ) * r ^ (N + 1)) * r ^ (n - N) = (d : ℝ) * r ^ (n + 1) := by
    calc
      ((d : ℝ) * r ^ (N + 1)) * r ^ (n - N) = (d : ℝ) * (r ^ (N + 1) * r ^ (n - N)) := by
        ring
      _ = (d : ℝ) * r ^ (n + 1) := by rw [hpow']
  calc
    dist
        (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
        (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)
        ≤ ((d : ℝ) * r ^ (N + 1)) * r ^ (n - N) / (1 - r) := hshift
    _ = (d : ℝ) * r ^ (n + 1) / (1 - r) := by rw [hpow]
    _ = (d : ℝ) * ((2 : ℝ) ^ (-(q : ℝ))) ^ (n + 1) /
          (1 - (2 : ℝ) ^ (-(q : ℝ))) := by
          rfl

/-- On samples with eventually good dyadic rows the version takes their limit. On the other
samples the path is constant at `X 0 ω`. -/
private noncomputable def cubeGoodRowVersion
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    (T q : ℝ≥0) (hq0 : 0 < q)
    (t : euclideanClosedCube d (T : ℝ)) (ω : Ω) : E := by
  classical
  exact if hgood : ∀ᶠ n in Filter.atTop, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n then
      let N := eventualCubeGoodRowStart (d := d) (X := X) (T := T) (q := q) hgood
      cubeGoodRowLimitPath
        (d := d)
        X
        T
        q
        hq0
        ω
        N
        (eventualCubeGoodRowStart_spec (d := d) (X := X) (T := T) (q := q) hgood)
        t
    else
      X 0 ω

/-- On almost every sample path, the cube dyadic
approximants converge to the good-row version at each fixed cube point. -/
private lemma ae_tendsto_cubeClippedDyadicApprox_to_cubeGoodRowVersion
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {T q : ℝ≥0}
    (hq0 : 0 < q)
    (hgood_ae :
      ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n)
    (t : euclideanClosedCube d (T : ℝ)) :
    ∀ᵐ ω ∂μ,
      Filter.Tendsto
        (fun n ↦ X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
        Filter.atTop
        (nhds (cubeGoodRowVersion (d := d) X T q hq0 t ω)) := by
  filter_upwards [hgood_ae] with ω hgood
  let N : ℕ := eventualCubeGoodRowStart (d := d) (X := X) (T := T) (q := q) hgood
  have hrows :
      ∀ n ≥ N, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n :=
    eventualCubeGoodRowStart_spec (d := d) (X := X) (T := T) (q := q) hgood
  have hshift :
      Filter.Tendsto
        (fun n ↦ X (cubeClippedDyadicApprox (d := d) T t (n + N)).1 ω)
        Filter.atTop
        (nhds (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)) :=
    tendsto_cubeGoodRowLimitPath_of_rowGoodFrom
      (d := d) (X := X) (T := T) (q := q) (ω := ω) (N := N) (t := t) hq0 hrows
  have hfull :
      Filter.Tendsto
        (fun n ↦ X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
        Filter.atTop
        (nhds (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)) := by
    -- Proof comment: dropping finitely many initial dyadic levels does not change the limit.
    exact (Filter.tendsto_add_atTop_iff_nat
      (f := fun n ↦ X (cubeClippedDyadicApprox (d := d) T t n).1 ω) N).mp <| by
        simpa [N] using hshift
  simpa [cubeGoodRowVersion, hgood, N] using hfull

/-- At each fixed cube point, the good-row version agrees
almost everywhere with the original process value. -/
private lemma aeEq_original_of_cubeGoodRowVersionAt
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {α β q T C : ℝ≥0}
    (hq0 : 0 < q)
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C)
    (hgood_ae :
      ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n)
    (t : euclideanClosedCube d (T : ℝ)) :
    X t.1 =ᵐ[μ] cubeGoodRowVersion (d := d) X T q hq0 t := by
  have hd_meas :
      ∀ n : ℕ,
        AEStronglyMeasurable
          (fun ω ↦ X (cubeClippedDyadicApprox (d := d) T t n).1 ω) μ := by
    intro n
    -- Proof comment: each fixed cube dyadic approximant is just evaluation of the cube-owner
    -- process at another cube point.
    let _ : MeasurableSpace E := borel E
    let _ : BorelSpace E := ⟨rfl⟩
    simpa using
      (hC.measurable (cubeClippedDyadicApprox (d := d) T t n)).aestronglyMeasurable
  -- Proof comment: the same dyadic approximants converge almost surely to the packaged version
  -- and in measure to the original process value.
  exact
    aeEq_original_of_metricDyadicExtension
      (μ := μ)
      (X := fun s ω ↦ X s.1 ω)
      (Y := cubeGoodRowVersion (d := d) X T q hq0)
      (t := t)
      (d := cubeClippedDyadicApprox (d := d) T t)
      hd_meas
      (ae_tendsto_cubeClippedDyadicApprox_to_cubeGoodRowVersion
        (d := d) (μ := μ) (X := X) (T := T) (q := q) hq0 hgood_ae t)
      (tendstoInMeasure_cubeClippedDyadicApprox_to_original
        (d := d) (μ := μ) (X := X) (α := α) (β := β) (T := T) (C := C) hC t)

/-- Every positive distance at most `1` sits between two successive
dyadic mesh sizes. -/
private lemma existsDyadicLevel_of_pos_dist_le_one
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < r ∧ r ≤ (1 / 2 : ℝ) ^ n := by
  -- Proof comment: this is the standard Archimedean dyadic scale choice on `(0, 1]`.
  simpa using
    exists_nat_pow_near_of_lt_one
      hr0
      hr1
      (show 0 < (1 / 2 : ℝ) by norm_num)
      (show (1 / 2 : ℝ) < 1 by norm_num)

/-- On a good sample path, the good-row version is locally
Hölder on sufficiently small balls. -/
private lemma locallyHolderWith_cubeGoodRowVersion_of_goodBranch
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {T q : ℝ≥0} {ω : Ω}
    (hq0 : 0 < q)
    (hgood : ∀ᶠ n in Filter.atTop, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n) :
    LocallyHolderWith q (fun t : euclideanClosedCube d (T : ℝ) ↦
      cubeGoodRowVersion (d := d) X T q hq0 t ω) := by
  let N : ℕ := eventualCubeGoodRowStart (d := d) (X := X) (T := T) (q := q) hgood
  have hrows :
      ∀ n ≥ N, ω ∉ cubeDyadicRowBadEvent (d := d) X T q n :=
    eventualCubeGoodRowStart_spec (d := d) (X := X) (T := T) (q := q) hgood
  let r : ℝ := (2 : ℝ) ^ (-(q : ℝ))
  have hq_real : 0 < (q : ℝ) := by
    exact_mod_cast hq0
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_lt_one : r < 1 := by
    -- Proof comment: the dyadic ratio `2^{-q}` is strictly less than `1`.
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : 1 < (2 : ℝ)) (by linarith)
  have hden_pos : 0 < 1 - r := by
    linarith
  let K : ℝ≥0 := ⟨(d : ℝ) * (1 + r) / (r * (1 - r)), by positivity⟩
  intro x
  refine ⟨Metric.ball x ((1 / 2 : ℝ) ^ (N + 2)), Metric.ball_mem_nhds _ (by positivity), K, ?_⟩
  intro s hs t ht
  by_cases hst0 : dist s t = 0
  · -- Proof comment: zero distance makes the Hölder estimate tautological.
    have hst_eq : s = t := dist_eq_zero.mp hst0
    simp [hst_eq]
  · have hst_pos : 0 < dist s t := by
      have hne : 0 ≠ dist s t := by
        simpa [eq_comm] using hst0
      exact lt_of_le_of_ne dist_nonneg hne
    have hsx : dist s x < (1 / 2 : ℝ) ^ (N + 2) := Metric.mem_ball.1 hs
    have hxt : dist x t < (1 / 2 : ℝ) ^ (N + 2) := by
      simpa [dist_comm] using Metric.mem_ball.1 ht
    have hsmall : dist s t ≤ (1 / 2 : ℝ) ^ (N + 1) := by
      have hsum :
          dist s x + dist x t < (1 / 2 : ℝ) ^ (N + 2) + (1 / 2 : ℝ) ^ (N + 2) := by
        linarith
      have hst_lt : dist s t < (1 / 2 : ℝ) ^ (N + 1) := by
        calc
          dist s t ≤ dist s x + dist x t := dist_triangle _ _ _
          _ < (1 / 2 : ℝ) ^ (N + 2) + (1 / 2 : ℝ) ^ (N + 2) := hsum
          _ = (1 / 2 : ℝ) ^ (N + 1) := by
                rw [show N + 2 = (N + 1) + 1 by omega, pow_succ]
                ring
      exact le_of_lt hst_lt
    have hone : dist s t ≤ (1 : ℝ) := by
      calc
        dist s t ≤ (1 / 2 : ℝ) ^ (N + 1) := hsmall
        _ ≤ 1 := by
              simpa using
                (pow_le_one₀ (show 0 ≤ (1 / 2 : ℝ) by norm_num)
                  (show (1 / 2 : ℝ) ≤ 1 by norm_num) :
                  (1 / 2 : ℝ) ^ (N + 1) ≤ 1)
    let xratio : ℝ := dist s t / ((1 / 2 : ℝ) ^ (N + 1))
    have hx_pos : 0 < xratio := by
      dsimp [xratio]
      positivity
    have hx_le_one : xratio ≤ 1 := by
      have hpow_pos : 0 < ((1 / 2 : ℝ) ^ (N + 1)) := by positivity
      exact (div_le_iff₀ hpow_pos).2 <| by
        simpa using hsmall
    obtain ⟨m, hm_lt, hm_le⟩ :=
      exists_nat_pow_near_of_lt_one
        hx_pos
        hx_le_one
        (show 0 < (1 / 2 : ℝ) by norm_num)
        (show (1 / 2 : ℝ) < 1 by norm_num)
    let n : ℕ := N + 1 + m
    have hn : N ≤ n := by
      dsimp [n]
      omega
    have hupper : dist s t ≤ (1 / 2 : ℝ) ^ n := by
      have hpow_pos : 0 < ((1 / 2 : ℝ) ^ (N + 1)) := by positivity
      have hmul := (div_le_iff₀ hpow_pos).mp hm_le
      dsimp [xratio, n] at hmul ⊢
      have hn_eq : n = m + (N + 1) := by
        dsimp [n]
        omega
      calc
        dist s t ≤ ((1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ (N + 1)) := hmul
        _ = (1 / 2 : ℝ) ^ n := by
              simp [hn_eq, pow_add, mul_comm]
    have hlower : (1 / 2 : ℝ) ^ (n + 1) < dist s t := by
      have hpow_pos : 0 < ((1 / 2 : ℝ) ^ (N + 1)) := by positivity
      have hmul := (lt_div_iff₀ hpow_pos).mp hm_lt
      dsimp [xratio, n] at hmul ⊢
      calc
        (1 / 2 : ℝ) ^ (n + 1)
            = ((1 / 2 : ℝ) ^ (m + 1)) * ((1 / 2 : ℝ) ^ (N + 1)) := by
                rw [show N + 1 + m + 1 = (m + 1) + (N + 1) by omega, pow_add]
        _ < dist s t := hmul
    have hs_tail :
        dist
            (X (cubeClippedDyadicApprox (d := d) T s n).1 ω)
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s) ≤
          (d : ℝ) * r ^ (n + 1) / (1 - r) := by
      simpa [r] using
        dist_cubeClippedDyadicApprox_cubeGoodRowLimitPath_le_of_rowGoodFrom
          (d := d) (X := X) (T := T) (q := q) (ω := ω) (N := N) (t := s) hq0 hrows hn
    have ht_tail :
        dist
            (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) ≤
          (d : ℝ) * r ^ (n + 1) / (1 - r) := by
      simpa [r] using
        dist_cubeClippedDyadicApprox_cubeGoodRowLimitPath_le_of_rowGoodFrom
          (d := d) (X := X) (T := T) (q := q) (ω := ω) (N := N) (t := t) hq0 hrows hn
    have hpair :
        dist
            (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
            (X (cubeClippedDyadicApprox (d := d) T s n).1 ω) ≤
          (d : ℝ) * r ^ n := by
      have hgoodn : ω ∉ cubeDyadicRowBadEvent (d := d) X T q n := hrows n hn
      have hupper' : dist s t ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
        simpa [one_div] using hupper
      simpa [r, dyadicStepThreshold_eq_geomRatio_pow] using
        cubeClippedDyadicApprox_pair_le_of_rowGood_of_dist_le
          (d := d) X T q s t n ω hupper' hgoodn
    have htriangle :
        dist
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) ≤
          dist
              (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
              (X (cubeClippedDyadicApprox (d := d) T s n).1 ω) +
            dist
              (X (cubeClippedDyadicApprox (d := d) T s n).1 ω)
              (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) +
            dist
              (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
              (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) := by
      calc
        dist
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)
            ≤
          dist
              (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
              (X (cubeClippedDyadicApprox (d := d) T s n).1 ω) +
            dist
              (X (cubeClippedDyadicApprox (d := d) T s n).1 ω)
              (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) := by
                exact dist_triangle _ _ _
        _ ≤
          dist
              (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
              (X (cubeClippedDyadicApprox (d := d) T s n).1 ω) +
            (dist
                (X (cubeClippedDyadicApprox (d := d) T s n).1 ω)
                (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) +
              dist
                (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
                (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)) := by
                  gcongr
                  exact dist_triangle _ _ _
        _ =
          dist
              (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
              (X (cubeClippedDyadicApprox (d := d) T s n).1 ω) +
            dist
              (X (cubeClippedDyadicApprox (d := d) T s n).1 ω)
              (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) +
            dist
              (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
              (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) := by
                ring
    have hsmall_row :
        dist
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) ≤
          ((d : ℝ) * (1 + r) / (1 - r)) * r ^ n := by
      calc
        dist
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)
            ≤
          dist
              (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
              (X (cubeClippedDyadicApprox (d := d) T s n).1 ω) +
            dist
              (X (cubeClippedDyadicApprox (d := d) T s n).1 ω)
              (X (cubeClippedDyadicApprox (d := d) T t n).1 ω) +
            dist
              (X (cubeClippedDyadicApprox (d := d) T t n).1 ω)
              (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) := htriangle
        _ ≤ (d : ℝ) * r ^ (n + 1) / (1 - r) + (d : ℝ) * r ^ n +
              (d : ℝ) * r ^ (n + 1) / (1 - r) := by
              exact add_le_add
                (add_le_add
                  (by simpa [dist_comm] using hs_tail)
                  (by simpa [dist_comm] using hpair))
                ht_tail
        _ = ((d : ℝ) * (1 + r) / (1 - r)) * r ^ n := by
              have hden_ne : (1 - r) ≠ 0 := hden_pos.ne'
              rw [pow_succ]
              field_simp [hden_ne]
              ring
    have hpow_lt :
        r ^ (n + 1) < dist s t ^ (q : ℝ) := by
      have hpow_lt' :
          ((1 / 2 : ℝ) ^ (n + 1)) ^ (q : ℝ) < dist s t ^ (q : ℝ) :=
        Real.rpow_lt_rpow
          (by positivity : 0 ≤ (1 / 2 : ℝ) ^ (n + 1))
          hlower
          hq_real
      calc
        r ^ (n + 1) = ((1 / 2 : ℝ) ^ (n + 1)) ^ (q : ℝ) := by
            rw [show r = (2 : ℝ) ^ (-(q : ℝ)) by rfl,
              ← dyadicStepThreshold_eq_geomRatio_pow (q := q) (n := n + 1),
              dyadicStepThreshold_eq_meshRpow (q := q) (n := n + 1)]
        _ < dist s t ^ (q : ℝ) := hpow_lt'
    have hrn_le :
        r ^ n ≤ dist s t ^ (q : ℝ) / r := by
      refine (le_div_iff₀ hr_pos).2 ?_
      simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hpow_lt.le
    have hreal :
        dist
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t) ≤
          (K : ℝ) * dist s t ^ (q : ℝ) := by
      calc
        dist
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
            (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)
            ≤ ((d : ℝ) * (1 + r) / (1 - r)) * r ^ n := hsmall_row
        _ ≤ ((d : ℝ) * (1 + r) / (1 - r)) * (dist s t ^ (q : ℝ) / r) := by
              gcongr
        _ = (K : ℝ) * dist s t ^ (q : ℝ) := by
              have hK : (K : ℝ) = (d : ℝ) * (1 + r) / (r * (1 - r)) := rfl
              rw [hK]
              have hden_ne : (1 - r) ≠ 0 := hden_pos.ne'
              field_simp [hr_pos.ne', hden_ne]
    have hpow :
        ENNReal.ofReal (dist s t ^ (q : ℝ)) =
          ENNReal.ofReal (dist s t) ^ (q : ℝ) := by
      exact (ENNReal.ofReal_rpow_of_nonneg (dist_nonneg : 0 ≤ dist s t) q.2).symm
    -- Proof comment: once the real Hölder bound is established, cast it to `ENNReal` and
    -- normalize the distance term into the `HolderOnWith` shape.
    calc
      edist
          (cubeGoodRowVersion (d := d) X T q hq0 s ω)
          (cubeGoodRowVersion (d := d) X T q hq0 t ω)
          = ENNReal.ofReal
              (dist
                (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows s)
                (cubeGoodRowLimitPath (d := d) X T q hq0 ω N hrows t)) := by
                  simp [cubeGoodRowVersion, hgood, N, edist_dist]
      _ ≤ ENNReal.ofReal ((K : ℝ) * dist s t ^ (q : ℝ)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (K : ℝ) * ENNReal.ofReal (dist s t ^ (q : ℝ)) := by
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (K : ℝ))]
      _ = (K : ℝ≥0∞) * ENNReal.ofReal (dist s t ^ (q : ℝ)) := by
            rw [ENNReal.ofReal_coe_nnreal]
      _ = (K : ℝ≥0∞) * (ENNReal.ofReal (dist s t) ^ (q : ℝ)) := by
            exact congrArg (fun z : ℝ≥0∞ ↦ (K : ℝ≥0∞) * z) hpow
      _ = (K : ℝ≥0∞) * edist s t ^ (q : ℝ) := by
            rw [edist_dist]

/-- On a positive-radius cube, the Kolmogorov increment condition yields a modification with
locally Hölder paths for each admissible exponent. -/
private theorem exists_locallyHolderVersion_on_positiveCubeSubtype
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {α β γ T C : ℝ≥0}
    (hT : 0 < T)
    (hγ₀ : 0 < γ)
    (hγ : γ < β / α)
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C) :
    ∃ YT : euclideanClosedCube d (T : ℝ) → Ω → E,
      (∀ t : euclideanClosedCube d (T : ℝ), X t.1 =ᵐ[μ] YT t) ∧
      (∀ ω : Ω,
        LocallyHolderWith γ (fun t : euclideanClosedCube d (T : ℝ) ↦ YT t ω)) := by
  by_cases hd : IsEmpty (Fin d)
  · let YT : euclideanClosedCube d (T : ℝ) → Ω → E := fun _ ω ↦ X 0 ω
    refine ⟨YT, ?_, ?_⟩
    · intro t
      -- Proof comment: in dimension `0`, the Euclidean cube subtype is a singleton, so the
      -- modification statement is immediate.
      have ht0 : (t : EuclideanSpace ℝ (Fin d)) = 0 := by
        ext i
        exact (hd.false i).elim
      simp [YT, ht0]
    · intro ω t
      -- Proof comment: in the zero-dimensional branch the chosen version is constant, hence
      -- locally Hölder with constant `0` on the whole subtype.
      refine ⟨Set.univ, Filter.univ_mem, 0, ?_⟩
      intro s _ u _
      simp [YT]
  let bad : ℕ → Set Ω := fun n ↦ cubeDyadicRowBadEvent (d := d) X T γ n
  have hαpos : 0 < (α : ℝ) := hC.p_pos
  have hγ_real : 0 < (γ : ℝ) := by
    exact_mod_cast hγ₀
  have hβ_real : 0 < (β : ℝ) := by
    have hmul_lt : (γ : ℝ) * α < β := by
      exact (lt_div_iff₀ hαpos).mp hγ
    nlinarith [hγ_real, hαpos, hmul_lt]
  have hβ : 0 < β := by
    exact_mod_cast hβ_real
  have hsumBad : Summable (fun n : ℕ ↦ μ.real (bad n)) :=
    summable_measureReal_cubeDyadicRowBadEvent
      (μ := μ)
      (X := X)
      (T := T)
      (α := α)
      (β := β)
      (C := C)
      (q := γ)
      hβ
      hC
      hγ
  have htsumBad : (∑' n : ℕ, μ (bad n)) ≠ ∞ := by
    -- Proof comment: the real-valued summability bound upgrades to the ENNReal summability
    -- hypothesis required by the first Borel-Cantelli lemma.
    simpa [ENNReal.ofReal_toReal, measure_ne_top] using hsumBad.tsum_ofReal_ne_top
  have hgood_ae : ∀ᵐ ω ∂μ, ∀ᶠ n in Filter.atTop, ω ∉ bad n :=
    MeasureTheory.ae_eventually_notMem htsumBad
  -- The dyadic limits give both fixed-time almost-sure agreement and local Hölder control.
  let YT : euclideanClosedCube d (T : ℝ) → Ω → E := cubeGoodRowVersion (d := d) X T γ hγ₀
  refine ⟨YT, ?_, ?_⟩
  · intro t
    -- Proof comment: the fixed-time modification statement comes from uniqueness of the limit in
    -- measure for the same dyadic approximants.
    simpa [YT] using
      aeEq_original_of_cubeGoodRowVersionAt
        (d := d) (μ := μ) (X := X) (α := α) (β := β) (q := γ) (T := T) (C := C)
        hγ₀
        hC
        hgood_ae
        t
  · intro ω
    by_cases hgood : ∀ᶠ n in Filter.atTop, ω ∉ bad n
    · -- Proof comment: on good paths, the packaged limit path satisfies a small-ball Hölder
      -- estimate obtained from the same-row pair bound plus the two geometric tails.
      simpa [YT, bad] using
        locallyHolderWith_cubeGoodRowVersion_of_goodBranch
          (d := d) (X := X) (T := T) (q := γ) (ω := ω) hγ₀ hgood
    · intro x
      refine ⟨Set.univ, Filter.univ_mem, 0, ?_⟩
      -- Proof comment: on the exceptional branch the packaged version is constant by
      -- construction.
      intro s _ t _
      simp [YT, cubeGoodRowVersion, bad, hgood]

/-- For a process on a probability space with values in a complete second-countable metric
space, the Kolmogorov bound on a nonnegative-radius closed cube gives, for each
`0 < γ < β / α`, a modification whose every path is globally `γ`-Hölder on that cube. -/
theorem exists_holderVersion_on_closedCube
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {α β γ T C : ℝ≥0}
    (hγ₀ : 0 < γ)
    (hγ : γ < β / α)
    (hC : IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C) :
    ∃ YT : euclideanClosedCube d (T : ℝ) → Ω → E,
      (∀ t : euclideanClosedCube d (T : ℝ), X t.1 =ᵐ[μ] YT t) ∧
      (∀ ω : Ω, ∃ K : ℝ≥0,
        HolderWith K γ (fun t : euclideanClosedCube d (T : ℝ) ↦ YT t ω)) := by
  classical
  by_cases hT : T = 0
  · subst hT
    let YT : euclideanClosedCube d (0 : ℝ) → Ω → E := fun _ ω ↦ X 0 ω
    refine ⟨YT, ?_, ?_⟩
    · intro t
      -- Proof comment: the zero-radius cube contains only the origin, so the modification
      -- property is tautological.
      have ht0 : (t : EuclideanSpace ℝ (Fin d)) = 0 :=
        eq_zero_of_mem_euclideanClosedCube_zero (d := d) t
      simp [YT, ht0]
    · intro ω
      refine ⟨0, ?_⟩
      intro s t
      -- Proof comment: on the singleton cube, the version is constant, hence globally Hölder with
      -- constant `0`.
      have hs0 : (s : EuclideanSpace ℝ (Fin d)) = 0 :=
        eq_zero_of_mem_euclideanClosedCube_zero (d := d) s
      have ht0 : (t : EuclideanSpace ℝ (Fin d)) = 0 :=
        eq_zero_of_mem_euclideanClosedCube_zero (d := d) t
      simp [YT]
  · have hTpos : 0 < T := by
      exact lt_of_le_of_ne T.2 (Ne.symm hT)
    rcases
        exists_locallyHolderVersion_on_positiveCubeSubtype
          (μ := μ)
          (X := X)
          (hT := hTpos)
          (hγ₀ := hγ₀)
          (hγ := hγ)
          (hC := hC) with
      ⟨YT, hmod, hloc⟩
    refine ⟨YT, hmod, ?_⟩
    intro ω
    -- Proof comment: once the positive-radius branch gives a locally Hölder path on the compact
    -- cube subtype, compactness upgrades it to a global Hölder estimate.
    exact LocallyHolderWith.exists_holderWith_of_compactSpace hγ₀ (hloc ω)
      (hcompact := isCompact_iff_compactSpace.mp (isCompact_euclideanClosedCube (d := d) (T : ℝ)))

/-- Let a Euclidean-indexed process on a probability space take values in a complete
second-countable metric space, and let `α, β > 0`. If each positive-radius centered cube
admits a Kolmogorov bound with exponents `α` and `d + β`, then for each `0 < γ < β / α`
there is a modification whose every sample path is locally `γ`-Hölder. -/
theorem exists_locallyHolderWith_version_of_euclidean_moment_bound
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : EuclideanSpace ℝ (Fin d) → Ω → E)
    {α β γ : ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β)
    (hγ₀ : 0 < γ) (hγ : γ < β / α)
    (hMoment :
      ∀ T : ℝ≥0, 0 < T →
        ∃ C : ℝ≥0, IsKolmogorovProcessOnEuclideanClosedCube μ X T α β C) :
    ∃ Y : EuclideanSpace ℝ (Fin d) → Ω → E,
      AreModifications μ X Y ∧ HasLocallyHolderPaths γ Y := by
  classical
  let cubeConst : ℕ → ℝ≥0 := fun n ↦ Classical.choose <|
    hMoment (closedCubeRadius n) (closedCubeRadius_pos n)
  have hCube :
      ∀ n : ℕ,
        IsKolmogorovProcessOnEuclideanClosedCube μ X (closedCubeRadius n) α β (cubeConst n) := by
    intro n
    exact (Classical.choose_spec <| hMoment (closedCubeRadius n) (closedCubeRadius_pos n))
  let cubeVersion :
      ∀ n : ℕ, nestedClosedCube d n → Ω → E :=
    fun n ↦ Classical.choose <|
      exists_holderVersion_on_closedCube
        (μ := μ)
        (X := X)
        (hγ₀ := hγ₀)
        (hγ := hγ)
        (hC := hCube n)
  have hCubeMod :
      ∀ n : ℕ, ∀ t : nestedClosedCube d n, X t.1 =ᵐ[μ] cubeVersion n t := by
    intro n
    exact (Classical.choose_spec <|
      exists_holderVersion_on_closedCube
        (μ := μ)
        (X := X)
        (hγ₀ := hγ₀)
        (hγ := hγ)
        (hC := hCube n)).1
  have hCubeHolder :
      ∀ n : ℕ, ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderWith K γ (fun t : nestedClosedCube d n ↦ cubeVersion n t ω) := by
    intro n
    exact (Classical.choose_spec <|
      exists_holderVersion_on_closedCube
        (μ := μ)
        (X := X)
        (hγ₀ := hγ₀)
        (hγ := hγ)
        (hC := hCube n)).2
  have hGood :
      ∀ᵐ ω ∂μ, ∀ n k,
        cubeVersion n (closedCubeDensePoint (d := d) n k) ω =
          cubeVersion (n + 1)
            (closedCubeInclusion (d := d) (Nat.le_succ n)
              (closedCubeDensePoint (d := d) n k)) ω := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
    let t : nestedClosedCube d n := closedCubeDensePoint (d := d) n k
    filter_upwards
        [hCubeMod n t,
          hCubeMod (n + 1) (closedCubeInclusion (d := d) (Nat.le_succ n) t)] with ω hsmall hlarge
    exact hsmall.symm.trans hlarge
  let Y : EuclideanSpace ℝ (Fin d) → Ω → E := fun t ω ↦
    if hω :
        ∀ n k,
          cubeVersion n (closedCubeDensePoint (d := d) n k) ω =
            cubeVersion (n + 1)
              (closedCubeInclusion (d := d) (Nat.le_succ n)
                (closedCubeDensePoint (d := d) n k)) ω then
      cubeVersion (Nat.ceil ‖t‖) ⟨t, self_mem_nestedClosedCube (d := d) t⟩ ω
    else
      X 0 ω
  refine ⟨Y, ?_, ?_⟩
  · intro t
    filter_upwards
        [hGood, hCubeMod (Nat.ceil ‖t‖) ⟨t, self_mem_nestedClosedCube (d := d) t⟩] with ω hω hmod
    -- Proof comment: on the full-measure good branch, the patched process simply evaluates the
    -- cube version indexed by the ceiling of `‖t‖`.
    simp [Y, hω, hmod]
  · intro ω x
    by_cases hω :
        ∀ n k,
          cubeVersion n (closedCubeDensePoint (d := d) n k) ω =
            cubeVersion (n + 1)
              (closedCubeInclusion (d := d) (Nat.le_succ n)
                (closedCubeDensePoint (d := d) n k)) ω
    · let N : ℕ := Nat.ceil ‖x‖ + 1
      rcases hCubeHolder N ω with ⟨K, hK⟩
      refine ⟨Metric.ball x 1, Metric.ball_mem_nhds _ zero_lt_one, K, ?_⟩
      intro t ht u hu
      let tN : nestedClosedCube d N := ⟨t, mem_nestedClosedCube_of_mem_ball (d := d) ht⟩
      let uN : nestedClosedCube d N := ⟨u, mem_nestedClosedCube_of_mem_ball (d := d) hu⟩
      have htEq :
          Y t ω = cubeVersion N tN ω := by
        have hle : Nat.ceil ‖t‖ ≤ N := by
          have hnorm : ‖t‖ ≤ ‖x‖ + 1 := by
            have hdist : dist t x < 1 := Metric.mem_ball.1 ht
            have hlt :
                ‖t‖ < ‖x‖ + 1 := by
              calc
                ‖t‖ = ‖(t - x) + x‖ := by abel_nf
                _ ≤ ‖t - x‖ + ‖x‖ := norm_add_le _ _
                _ < 1 + ‖x‖ := by
                      gcongr
                      simpa [dist_eq_norm] using hdist
                _ = ‖x‖ + 1 := by ring
            exact le_of_lt hlt
          rw [Nat.ceil_le]
          change ‖t‖ ≤ ((Nat.ceil ‖x‖ + 1 : ℕ) : ℝ)
          have hxceil1 : ‖x‖ + 1 ≤ ((Nat.ceil ‖x‖ + 1 : ℕ) : ℝ) := by
            simpa using add_le_add_right (Nat.le_ceil ‖x‖) (1 : ℝ)
          exact le_trans hnorm hxceil1
        have hcompat :=
          nestedCubeVersion_eq_of_good
            (d := d)
            (γ := γ)
            (Y := cubeVersion)
            (hHolder := hCubeHolder)
            (hγ₀ := hγ₀)
            hω
            hle
            ⟨t, self_mem_nestedClosedCube (d := d) t⟩
        simpa [Y, hω, tN, closedCubeInclusion] using hcompat
      have huEq :
          Y u ω = cubeVersion N uN ω := by
        have hle : Nat.ceil ‖u‖ ≤ N := by
          have hnorm : ‖u‖ ≤ ‖x‖ + 1 := by
            have hdist : dist u x < 1 := Metric.mem_ball.1 hu
            have hlt :
                ‖u‖ < ‖x‖ + 1 := by
              calc
                ‖u‖ = ‖(u - x) + x‖ := by abel_nf
                _ ≤ ‖u - x‖ + ‖x‖ := norm_add_le _ _
                _ < 1 + ‖x‖ := by
                      gcongr
                      simpa [dist_eq_norm] using hdist
                _ = ‖x‖ + 1 := by ring
            exact le_of_lt hlt
          rw [Nat.ceil_le]
          change ‖u‖ ≤ ((Nat.ceil ‖x‖ + 1 : ℕ) : ℝ)
          have hxceil1 : ‖x‖ + 1 ≤ ((Nat.ceil ‖x‖ + 1 : ℕ) : ℝ) := by
            simpa using add_le_add_right (Nat.le_ceil ‖x‖) (1 : ℝ)
          exact le_trans hnorm hxceil1
        have hcompat :=
          nestedCubeVersion_eq_of_good
            (d := d)
            (γ := γ)
            (Y := cubeVersion)
            (hHolder := hCubeHolder)
            (hγ₀ := hγ₀)
            hω
            hle
            ⟨u, self_mem_nestedClosedCube (d := d) u⟩
        simpa [Y, hω, uN, closedCubeInclusion] using hcompat
      -- Proof comment: inside a unit ball around `x`, the patched process agrees with one fixed
      -- cube version, so the Hölder estimate comes directly from that version.
      calc
        edist (Y t ω) (Y u ω) = edist (cubeVersion N tN ω) (cubeVersion N uN ω) := by
          rw [htEq, huEq]
        _ ≤ K * edist tN uN ^ (γ : ℝ) := hK tN uN
        _ = K * edist t u ^ (γ : ℝ) := by
              rfl
    · refine ⟨Set.univ, Filter.univ_mem, 0, ?_⟩
      -- Proof comment: on the exceptional branch we deliberately fall back to the constant path
      -- `X 0 ω`, which is trivially Hölder on every set.
      intro t ht u hu
      simp [Y, hω]

end ProbabilityTheory
