/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Kolmogorov
public import ReasLib.Probability.Process.Kolmogorov.Euclidean
import ReasLib.Probability.Process.Modification.Holder
import ReasLib.Probability.Process.KolmogorovChentsov.Global
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Kolmogorov–Chentsov for metric-valued processes

For processes with values in a complete second-countable metric space, a
Kolmogorov increment bound on a finite time interval gives a Hölder
modification on that interval. Bounds on all finite horizons give a single
modification with locally Hölder paths for each positive exponent admissible
on every horizon. On any fixed interval and for any exponent admissible
there, a deterministic Hölder constant can be chosen to hold with arbitrarily
high probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 21.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MetricSpace E]

section FiniteIntervalMetricVersion

variable {μ : Measure Ω} [IsProbabilityMeasure μ] [CompleteSpace E] [SecondCountableTopology E]

/-- The ambient Euclidean distance on a closed-cube subtype agrees with
the subtype distance. -/
private lemma edist_euclideanClosedCubeSubtype_eq
    {R : ℝ≥0} (s t : euclideanClosedCube 1 (R : ℝ)) :
    edist ((s : EuclideanSpace ℝ (Fin 1))) ((t : EuclideanSpace ℝ (Fin 1))) = edist s t := by
  rfl

/-- Embed `ℝ` into `ℝ¹` along the unique coordinate axis. -/
private noncomputable def realToEuclidean1 : ℝ → EuclideanSpace ℝ (Fin 1) :=
  fun t ↦ EuclideanSpace.single 0 t

/-- The one-dimensional Euclidean embedding preserves distance. -/
private lemma dist_realToEuclidean1 (x y : ℝ) :
    dist (realToEuclidean1 x) (realToEuclidean1 y) = dist x y := by
  simp [realToEuclidean1]

/-- Every point of `ℝ¹` is the image of its unique coordinate. -/
private lemma euclidean1_eq_realToEuclidean1 (x : EuclideanSpace ℝ (Fin 1)) :
    x = realToEuclidean1 (x 0) := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [realToEuclidean1]

/-- In dimension one, the ambient Euclidean distance is exactly the
distance of the unique coordinate. -/
private lemma dist_coord_zero_eq_dist (x y : EuclideanSpace ℝ (Fin 1)) :
    dist (x 0) (y 0) = dist x y := by
  conv_rhs => rw [euclidean1_eq_realToEuclidean1 x, euclidean1_eq_realToEuclidean1 y]
  exact (dist_realToEuclidean1 (x 0) (y 0)).symm

/-- Clip a real time into the finite interval `[0,T]`. -/
private noncomputable def clipRealToIcc (T : NNReal) (x : ℝ) : ℝ :=
  max 0 (min (T : ℝ) x)

/-- The clipped real time, viewed as an element of `ℝ≥0`. -/
private noncomputable def clipToIcc (T : NNReal) (x : ℝ) : NNReal :=
  Real.toNNReal (clipRealToIcc T x)

/-- The clipping map lands in the target interval `[0,T]`. -/
private lemma clipToIcc_mem_Icc (T : NNReal) (x : ℝ) :
    clipToIcc T x ∈ Set.Icc (0 : NNReal) T := by
  constructor
  · simp [clipToIcc]
  · have hclip_le : clipRealToIcc T x ≤ (T : ℝ) := by
      unfold clipRealToIcc
      exact max_le T.coe_nonneg (min_le_left _ _)
    simpa [clipToIcc] using Real.toNNReal_mono hclip_le

/-- Clipping fixes times that already lie in `[0,T]`. -/
private lemma clipToIcc_eq_of_le {T t : NNReal} (ht : t ≤ T) :
    clipToIcc T (t : ℝ) = t := by
  unfold clipToIcc clipRealToIcc
  have hmin : min (T : ℝ) (t : ℝ) = t := min_eq_right ht
  simp [hmin]

/-- Clipping to `[0,T]` is 1-Lipschitz. -/
private lemma dist_clipToIcc_le (T : NNReal) (x y : ℝ) :
    dist (clipToIcc T x) (clipToIcc T y) ≤ dist x y := by
  have hclipReal :
      LipschitzWith 1 (clipRealToIcc T) := by
    unfold clipRealToIcc
    exact (LipschitzWith.id.const_min (T : ℝ)).const_max 0
  have htoNN :
      dist (clipToIcc T x) (clipToIcc T y) ≤
        dist (clipRealToIcc T x) (clipRealToIcc T y) := by
    simpa [clipToIcc] using
      Real.lipschitzWith_toNNReal.dist_le_mul (clipRealToIcc T x) (clipRealToIcc T y)
  exact htoNN.trans <| by
    simpa using hclipReal.dist_le_mul x y

/-- A process on a probability space with values in a complete second-countable metric space
and a Kolmogorov bound on `[0,T]` has a version on that interval whose every path is `q`-Hölder
whenever `0 < q < β / α`. The Hölder constant may depend on the sample. -/
public theorem IsKolmogorovProcessOnIcc.exists_holderModification_metric
    {X : NNReal → Ω → E} {T α β C q : ℝ≥0}
    (h : IsKolmogorovProcessOnIcc μ X T α β C)
    (hq0 : 0 < q)
    (hq : (q : ℝ) < β / α) :
    ∃ Y : NNReal → Ω → E,
      (∀ t : NNReal, t ≤ T → X t =ᵐ[μ] Y t) ∧
      (∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K q (fun t : NNReal ↦ Y t ω) (Set.Icc (0 : NNReal) T)) := by
  let Xclip : EuclideanSpace ℝ (Fin 1) → Ω → E := fun z ω ↦ X (clipToIcc T (z 0)) ω
  have hclipCube :
      ∀ R : ℝ≥0, 0 < R → ∃ C' : ℝ≥0,
        IsKolmogorovProcessOnEuclideanClosedCube μ Xclip R α β C' := by
    intro R hR
    refine ⟨C, ?_⟩
    refine
      { measurablePair := ?_
        kolmogorovCondition := ?_
        p_pos := ?_
        q_pos := ?_ }
    · intro s t
      have hsIcc := clipToIcc_mem_Icc T (s.1 0)
      have htIcc := clipToIcc_mem_Icc T (t.1 0)
      -- Proof comment: the clipped one-dimensional process is measured by evaluating the original
      -- interval-restricted Kolmogorov process at the clipped times.
      simpa [Xclip] using
        h.isKolmogorovProcess.measurablePair
          ⟨clipToIcc T (s.1 0), hsIcc⟩
          ⟨clipToIcc T (t.1 0), htIcc⟩
    · intro s t
      have hsIcc := clipToIcc_mem_Icc T (s.1 0)
      have htIcc := clipToIcc_mem_Icc T (t.1 0)
      have hclipdist :
          edist (clipToIcc T (s.1 0)) (clipToIcc T (t.1 0)) ≤ edist (s : EuclideanSpace ℝ (Fin 1)) (t : EuclideanSpace ℝ (Fin 1)) := by
        have hclipdist' :
            dist (clipToIcc T (s.1 0)) (clipToIcc T (t.1 0)) ≤ dist (s : EuclideanSpace ℝ (Fin 1)) (t : EuclideanSpace ℝ (Fin 1)) := by
          calc
              dist (clipToIcc T (s.1 0)) (clipToIcc T (t.1 0)) ≤ dist (s.1 0) (t.1 0) :=
                dist_clipToIcc_le T (s.1 0) (t.1 0)
            _ = dist (s : EuclideanSpace ℝ (Fin 1)) (t : EuclideanSpace ℝ (Fin 1)) := dist_coord_zero_eq_dist s t
        simpa [edist_dist] using ENNReal.ofReal_le_ofReal hclipdist'
      have hclipdist_sub :
          edist (clipToIcc T (s.1 0)) (clipToIcc T (t.1 0)) ≤ edist s t := by
        simpa [edist_euclideanClosedCubeSubtype_eq] using hclipdist
      have hclipdist_pow :
          edist (clipToIcc T (s.1 0)) (clipToIcc T (t.1 0)) ^ (((1 : ℝ≥0) : ℝ) + (β : ℝ)) ≤
            edist s t ^ (((1 : ℝ≥0) : ℝ) + (β : ℝ)) := by
        exact ENNReal.rpow_le_rpow hclipdist_sub (by positivity)
      -- Proof comment: the clipped coordinate map is 1-Lipschitz, so the original interval
      -- increment estimate upgrades directly to the one-dimensional cube estimate.
      have hFinal :
          ∫⁻ ω, edist (Xclip s ω) (Xclip t ω) ^ (α : ℝ) ∂μ ≤
            (C : ℝ≥0∞) * edist s t ^ (((1 : ℝ≥0) : ℝ) + (β : ℝ)) := by
        calc
          ∫⁻ ω, edist (Xclip s ω) (Xclip t ω) ^ (α : ℝ) ∂μ
              ≤ (C : ℝ≥0∞) *
                  edist (clipToIcc T (s.1 0)) (clipToIcc T (t.1 0)) ^ (((1 : ℝ≥0) + β : ℝ)) := by
                    simpa [Xclip, edist_comm] using
                      h.increment_lintegral_le
                        (s := clipToIcc T (s.1 0))
                        (t := clipToIcc T (t.1 0))
                        hsIcc.2
                        htIcc.2
          _ = (C : ℝ≥0∞) *
                edist (clipToIcc T (s.1 0)) (clipToIcc T (t.1 0)) ^
                  (((1 : ℝ≥0) : ℝ) + (β : ℝ)) := by
                rfl
          _ ≤ (C : ℝ≥0∞) * edist s t ^ (((1 : ℝ≥0) : ℝ) + (β : ℝ)) := by
                simpa [mul_comm] using
                  mul_le_mul_left hclipdist_pow (C : ℝ≥0∞)
      simpa using hFinal
    · exact_mod_cast h.alpha_pos
    · exact add_pos_of_nonneg_of_pos (NNReal.coe_nonneg _) (by exact_mod_cast h.beta_pos)
  have hqNNReal : q < β / α := by
    exact_mod_cast hq
  rcases exists_locallyHolderWith_version_of_euclidean_moment_bound
      μ Xclip h.alpha_pos h.beta_pos hq0 hqNNReal hclipCube with
    ⟨YEuclid, hmodEuclid, hHolderEuclid⟩
  let Y : NNReal → Ω → E := fun t ω ↦ YEuclid (realToEuclidean1 (t : ℝ)) ω
  refine ⟨Y, ?_, ?_⟩
  · intro t htT
    -- Proof comment: on `[0,T]`, the clipped one-dimensional process agrees with the original
    -- process, so the Euclidean modification restricts back to a finite-horizon version.
    have hclipEq : clipToIcc T (t : ℝ) = t := clipToIcc_eq_of_le htT
    simpa [Y, Xclip, realToEuclidean1, hclipEq] using
      hmodEuclid (realToEuclidean1 (t : ℝ))
  · intro ω
    let fω : Set.Icc (0 : NNReal) T → E :=
      fun t ↦ YEuclid (realToEuclidean1 ((t : NNReal) : ℝ)) ω
    have hlocEuclid : LocallyHolderWith q (fun z : EuclideanSpace ℝ (Fin 1) ↦ YEuclid z ω) := by
      intro z
      simpa using hHolderEuclid ω z
    have hlocIcc : LocallyHolderWith q fω := by
      intro x
      rcases hlocEuclid.exists_holderOnWith_ball
          (realToEuclidean1 ((x : NNReal) : ℝ)) with
        ⟨ε, hε, C, hC⟩
      refine ⟨Metric.ball x ε, Metric.ball_mem_nhds _ hε, C, ?_⟩
      intro u hu v hv
      have huE :
          realToEuclidean1 ((u : NNReal) : ℝ) ∈
            Metric.ball (realToEuclidean1 ((x : NNReal) : ℝ)) ε := by
        exact Metric.mem_ball.2 <| by
          simpa [dist_realToEuclidean1, Subtype.dist_eq, NNReal.dist_eq, Real.dist_eq] using
            Metric.mem_ball.1 hu
      have hvE :
          realToEuclidean1 ((v : NNReal) : ℝ) ∈
            Metric.ball (realToEuclidean1 ((x : NNReal) : ℝ)) ε := by
        exact Metric.mem_ball.2 <| by
          simpa [dist_realToEuclidean1, Subtype.dist_eq, NNReal.dist_eq, Real.dist_eq] using
            Metric.mem_ball.1 hv
      -- Proof comment: the map `t ↦ (t)` from the interval subtype into `ℝ¹` is an isometry, so
      -- the Euclidean local Hölder estimate transfers verbatim to the interval subtype.
      simpa [fω, edist_dist, dist_realToEuclidean1, Subtype.dist_eq, NNReal.dist_eq, Real.dist_eq] using
        hC
          (realToEuclidean1 ((u : NNReal) : ℝ))
          huE
          (realToEuclidean1 ((v : NNReal) : ℝ))
          hvE
    have hcompact : CompactSpace (Set.Icc (0 : NNReal) T) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    rcases LocallyHolderWith.exists_holderWith_of_compactSpace hq0 hlocIcc
        (hcompact := hcompact) with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    -- Proof comment: a global Hölder estimate on the interval subtype is exactly the desired
    -- `HolderOnWith` statement on `[0,T]`.
    intro s hs t ht
    simpa [Y, fω] using hK ⟨s, hs⟩ ⟨t, ht⟩

end FiniteIntervalMetricVersion

section MetricPatchedProcess

variable {μ : Measure Ω} [IsProbabilityMeasure μ] [CompleteSpace E] [SecondCountableTopology E]

/-- Choose a fallback value for the patched process from the original
process at time `0`. -/
private noncomputable def defaultValueOfProcess
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : NNReal → Ω → E) : E :=
  X 0 (Classical.choice (MeasureTheory.nonempty_of_isProbabilityMeasure μ))

/-- Metric-valued witness slots record an integer horizon, a positive
rational exponent, and the corresponding finite-horizon Kolmogorov data. -/
private abbrev WitnessSlotMetric (μ : Measure Ω) (X : NNReal → Ω → E) : Type :=
  {iq : ℕ × PositiveRatExponent //
    ∃ α β C : ℝ≥0,
      IsKolmogorovProcessOnIcc μ X iq.1 α β C ∧ ((positiveRatExponent iq.2 : ℝ)) < β / α}

/-- The patched metric family is indexed by baseline integer horizons and
admissible witness slots. -/
private abbrev FamilyIndexMetric (μ : Measure Ω) (X : NNReal → Ω → E) :=
  Sum ℕ (WitnessSlotMetric μ X)

/-- Each metric family index carries the interval on which its version is
defined. -/
private def familyHorizonMetric {X : NNReal → Ω → E} : FamilyIndexMetric μ X → NNReal :=
  Sum.elim (fun n ↦ n) (fun w ↦ w.1.1)

/-- Each metric family index carries the Hölder exponent of its version. -/
private def familyExponentMetric {X : NNReal → Ω → E} (rBase : ℕ → ℝ≥0) :
    FamilyIndexMetric μ X → ℝ≥0 :=
  Sum.elim rBase (fun w ↦ positiveRatExponent w.1.2)

/-- Evaluate the baseline or witness version attached to a metric family
index. -/
private def familyVersionMetric {X : NNReal → Ω → E}
    (YBase : ℕ → NNReal → Ω → E)
    (YWitness : WitnessSlotMetric μ X → NNReal → Ω → E) :
    FamilyIndexMetric μ X → NNReal → Ω → E :=
  Sum.elim YBase YWitness

/-- The baseline metric family member used to define the patched process
at time `t`. -/
private def baseIndexOfMetric {X : NNReal → Ω → E} (t : NNReal) : FamilyIndexMetric μ X :=
  Sum.inl (Nat.ceil (t : ℝ))

/-- The global `E`-valued process obtained by patching the baseline family
outside one master null set. -/
private def patchedProcessMetric {X : NNReal → Ω → E}
    (default : E)
    (YBase : ℕ → NNReal → Ω → E)
    (YWitness : WitnessSlotMetric μ X → NNReal → Ω → E)
    (N : Set Ω) :
    NNReal → Ω → E := by
  classical
  exact fun t ω ↦
    if ω ∈ N then
      default
    else
      familyVersionMetric (μ := μ) (X := X) YBase YWitness
        (baseIndexOfMetric (μ := μ) (X := X) t) t ω

/-- Finite-interval versions with pathwise Hölder bounds, indexed by integer horizons for the
baseline family and by admissible horizon–exponent pairs for the rational witness family. -/
private structure HolderFamiliesDataMetric (μ : Measure Ω) (X : NNReal → Ω → E) where
  rBase : ℕ → ℝ≥0
  YBase : ℕ → NNReal → Ω → E
  YWitness : WitnessSlotMetric μ X → NNReal → Ω → E
  hrBasePos : ∀ n : ℕ, 0 < rBase n
  hYBaseMod : ∀ n : ℕ, ∀ t : NNReal, t ≤ n → X t =ᵐ[μ] YBase n t
  hYBaseHolder :
    ∀ n : ℕ, ∀ ω : Ω, ∃ K : ℝ≥0,
      HolderOnWith K (rBase n) (fun t : NNReal ↦ YBase n t ω) (Set.Icc (0 : NNReal) n)
  hYWitnessMod :
    ∀ w : WitnessSlotMetric μ X, ∀ t : NNReal, t ≤ w.1.1 → X t =ᵐ[μ] YWitness w t
  hYWitnessHolder :
    ∀ w : WitnessSlotMetric μ X, ∀ ω : Ω, ∃ K : ℝ≥0,
      HolderOnWith K (positiveRatExponent w.1.2)
        (fun t : NNReal ↦ YWitness w t ω) (Set.Icc (0 : NNReal) w.1.1)

section

variable {X : NNReal → Ω → E}

/-- Evaluate the baseline or witness version selected by the family index. -/
def HolderFamiliesDataMetric.toIndexedVersions (data : HolderFamiliesDataMetric μ X) :
    FamilyIndexMetric μ X → NNReal → Ω → E :=
  familyVersionMetric (μ := μ) (X := X) data.YBase data.YWitness

end

/-- A patched modification with its finite-horizon versions, a constant fallback, and a null set
outside which the versions agree on every common interval. -/
private structure PatchedProcessDataMetric (μ : Measure Ω) (X : NNReal → Ω → E) where
  default : E
  rBase : ℕ → ℝ≥0
  YBase : ℕ → NNReal → Ω → E
  YWitness : WitnessSlotMetric μ X → NNReal → Ω → E
  N : Set Ω
  hrBasePos : ∀ n : ℕ, 0 < rBase n
  hYBaseMod : ∀ n : ℕ, ∀ t : NNReal, t ≤ n → X t =ᵐ[μ] YBase n t
  hYBaseHolder :
    ∀ n : ℕ, ∀ ω : Ω, ∃ K : ℝ≥0,
      HolderOnWith K (rBase n) (fun t : NNReal ↦ YBase n t ω) (Set.Icc (0 : NNReal) n)
  hYWitnessHolder :
    ∀ w : WitnessSlotMetric μ X, ∀ ω : Ω, ∃ K : ℝ≥0,
      HolderOnWith K (positiveRatExponent w.1.2)
        (fun t : NNReal ↦ YWitness w t ω) (Set.Icc (0 : NNReal) w.1.1)
  hBaseIndexLe :
    ∀ t : NNReal,
      t ≤ familyHorizonMetric (μ := μ) (X := X) (baseIndexOfMetric (μ := μ) (X := X) t)
  hNZero : μ N = 0
  hModXtilde :
    AreModifications μ X (patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N)
  hPatch :
    ∀ ⦃ω : Ω⦄, ω ∉ N →
      ∀ i j : FamilyIndexMetric (μ := μ) X, ∀ t : NNReal,
        t ≤ min (familyHorizonMetric (μ := μ) (X := X) i)
          (familyHorizonMetric (μ := μ) (X := X) j) →
          familyVersionMetric (μ := μ) (X := X) YBase YWitness i t ω =
            familyVersionMetric (μ := μ) (X := X) YBase YWitness j t ω

section

variable {X : NNReal → Ω → E}

/-- Evaluate the patched process using the fallback value on the exceptional set. -/
def PatchedProcessDataMetric.toProcess (data : PatchedProcessDataMetric μ X) :
    NNReal → Ω → E :=
  patchedProcessMetric (μ := μ) (X := X) data.default data.YBase data.YWitness data.N

end

/-- Moment bounds on every finite horizon give baseline Hölder versions at exponent
`β / (2 * α)` and witness versions at each admissible positive rational exponent. -/
private def HolderFamiliesDataMetric.ofKolmogorovBounds
    {X : NNReal → Ω → E}
    (hbound :
      ∀ T : NNReal,
        ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C) :
    HolderFamiliesDataMetric μ X := by
  classical
  let αBase : ℕ → ℝ≥0 := fun n ↦ Classical.choose (hbound n)
  let βBase : ℕ → ℝ≥0 := fun n ↦ Classical.choose (Classical.choose_spec (hbound n))
  let CBase : ℕ → ℝ≥0 := fun n ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hbound n)))
  have hKolBase : ∀ n : ℕ, IsKolmogorovProcessOnIcc μ X n (αBase n) (βBase n) (CBase n) := by
    intro n
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hbound n)))
  let rBase : ℕ → ℝ≥0 := fun n ↦ βBase n / (2 * αBase n)
  have hrBasePos : ∀ n : ℕ, 0 < rBase n := by
    intro n
    -- Proof comment: the baseline exponent is a fixed positive fraction of `β / α`.
    dsimp [rBase]
    have hα : 0 < αBase n := (hKolBase n).alpha_pos
    have hβ : 0 < βBase n := (hKolBase n).beta_pos
    positivity
  have hrBaseLt : ∀ n : ℕ, ((rBase n : ℝ≥0) : ℝ) < βBase n / αBase n := by
    intro n
    -- Proof comment: dividing by `2 * α` keeps the baseline exponent below the admissible
    -- threshold `β / α`.
    have hα : 0 < (αBase n : ℝ) := by
      exact_mod_cast (hKolBase n).alpha_pos
    have hβ : 0 < (βBase n : ℝ) := by
      exact_mod_cast (hKolBase n).beta_pos
    have htwoα : 0 < (((2 : ℝ≥0) * αBase n : ℝ)) := by
      positivity
    have hαlt : (αBase n : ℝ) < (((2 : ℝ≥0) * αBase n : ℝ)) := by
      calc
        (αBase n : ℝ) < (αBase n : ℝ) + (αBase n : ℝ) := by linarith
        _ = (((2 : ℝ≥0) * αBase n : ℝ)) := by
          norm_num [two_mul]
    change (βBase n : ℝ) / ((2 : ℝ≥0) * αBase n) < (βBase n : ℝ) / (αBase n : ℝ)
    exact (div_lt_div_iff_of_pos_left hβ htwoα hα).2 hαlt
  let YBase : ℕ → NNReal → Ω → E := fun n ↦
    Classical.choose <|
      IsKolmogorovProcessOnIcc.exists_holderModification_metric
        (μ := μ)
        (X := X)
        (T := n)
        (α := αBase n)
        (β := βBase n)
        (C := CBase n)
        (q := rBase n)
        (hKolBase n)
        (hrBasePos n)
        (hrBaseLt n)
  have hYBaseSpec :
      ∀ n : ℕ,
        (∀ t : NNReal, t ≤ n → X t =ᵐ[μ] YBase n t) ∧
          (∀ ω : Ω, ∃ K : ℝ≥0,
            HolderOnWith K (rBase n) (fun t : NNReal ↦ YBase n t ω) (Set.Icc (0 : NNReal) n)) := by
    intro n
    -- Proof comment: each baseline family member is the finite-horizon metric version produced
    -- at the baseline exponent `β / (2α)`.
    exact Classical.choose_spec <|
      IsKolmogorovProcessOnIcc.exists_holderModification_metric
        (μ := μ)
        (X := X)
        (T := n)
        (α := αBase n)
        (β := βBase n)
        (C := CBase n)
        (q := rBase n)
        (hKolBase n)
        (hrBasePos n)
        (hrBaseLt n)
  let witnessAlpha : WitnessSlotMetric (μ := μ) X → ℝ≥0 := fun w ↦ Classical.choose w.2
  let witnessBeta : WitnessSlotMetric (μ := μ) X → ℝ≥0 := fun w ↦
    Classical.choose (Classical.choose_spec w.2)
  let witnessC : WitnessSlotMetric (μ := μ) X → ℝ≥0 := fun w ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec w.2))
  have hWitnessData :
      ∀ w : WitnessSlotMetric (μ := μ) X,
        IsKolmogorovProcessOnIcc μ X w.1.1 (witnessAlpha w) (witnessBeta w) (witnessC w) ∧
          ((positiveRatExponent w.1.2 : ℝ)) < witnessBeta w / witnessAlpha w := by
    intro w
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec w.2))
  let YWitness : WitnessSlotMetric (μ := μ) X → NNReal → Ω → E := fun w ↦
    Classical.choose <|
      IsKolmogorovProcessOnIcc.exists_holderModification_metric
        (μ := μ)
        (X := X)
        (T := w.1.1)
        (α := witnessAlpha w)
        (β := witnessBeta w)
        (C := witnessC w)
        (q := positiveRatExponent w.1.2)
        (hWitnessData w).1
        (positiveRatExponent_pos w.1.2)
        (hWitnessData w).2
  have hYWitnessSpec :
      ∀ w : WitnessSlotMetric (μ := μ) X,
        (∀ t : NNReal, t ≤ w.1.1 → X t =ᵐ[μ] YWitness w t) ∧
          (∀ ω : Ω, ∃ K : ℝ≥0,
            HolderOnWith K (positiveRatExponent w.1.2)
              (fun t : NNReal ↦ YWitness w t ω) (Set.Icc (0 : NNReal) w.1.1)) := by
    intro w
    -- Proof comment: witness family members use the positive rational exponent stored in the
    -- witness slot itself.
    exact Classical.choose_spec <|
      IsKolmogorovProcessOnIcc.exists_holderModification_metric
        (μ := μ)
        (X := X)
        (T := w.1.1)
        (α := witnessAlpha w)
        (β := witnessBeta w)
        (C := witnessC w)
        (q := positiveRatExponent w.1.2)
        (hWitnessData w).1
        (positiveRatExponent_pos w.1.2)
        (hWitnessData w).2
  refine
    { rBase := rBase
      YBase := YBase
      YWitness := YWitness
      hrBasePos := hrBasePos
      hYBaseMod := fun n ↦ (hYBaseSpec n).1
      hYBaseHolder := fun n ↦ (hYBaseSpec n).2
      hYWitnessMod := fun w ↦ (hYWitnessSpec w).1
      hYWitnessHolder := fun w ↦ (hYWitnessSpec w).2 }

/-- A countable family of finite-horizon metric-valued Hölder versions
patches into one global modification outside a master null set. -/
private def PatchedProcessDataMetric.ofHolderFamilies
    {X : NNReal → Ω → E}
    (data : HolderFamiliesDataMetric μ X) :
    PatchedProcessDataMetric μ X := by
  classical
  let Y := data.toIndexedVersions
  let r := familyExponentMetric (μ := μ) (X := X) data.rBase
  let default := defaultValueOfProcess (μ := μ) X
  have hmod :
      ∀ i : FamilyIndexMetric (μ := μ) X,
        ∀ t : NNReal, t ≤ familyHorizonMetric (μ := μ) (X := X) i → X t =ᵐ[μ] Y i t := by
    intro i t ht
    -- Proof comment: each metric family index is either a baseline horizon or a witness slot,
    -- so the modification property is read from the corresponding packaged field.
    cases i with
    | inl n =>
        simpa [Y, HolderFamiliesDataMetric.toIndexedVersions, familyVersionMetric,
          familyHorizonMetric] using data.hYBaseMod n t ht
    | inr w =>
        simpa [Y, HolderFamiliesDataMetric.toIndexedVersions, familyVersionMetric,
          familyHorizonMetric] using data.hYWitnessMod w t ht
  have hr :
      ∀ i : FamilyIndexMetric (μ := μ) X, 0 < r i := by
    intro i
    cases i with
    | inl n =>
        simpa [r, familyExponentMetric] using data.hrBasePos n
    | inr w =>
        simpa [r, familyExponentMetric] using positiveRatExponent_pos w.1.2
  have hY :
      ∀ i : FamilyIndexMetric (μ := μ) X, ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K (r i) (fun t : NNReal ↦ Y i t ω)
          (Set.Icc (0 : NNReal) (familyHorizonMetric (μ := μ) (X := X) i)) := by
    intro i ω
    cases i with
    | inl n =>
        simpa [Y, r, HolderFamiliesDataMetric.toIndexedVersions, familyVersionMetric,
          familyExponentMetric, familyHorizonMetric] using data.hYBaseHolder n ω
    | inr w =>
        simpa [Y, r, HolderFamiliesDataMetric.toIndexedVersions, familyVersionMetric,
          familyExponentMetric, familyHorizonMetric] using data.hYWitnessHolder w ω
  let patchWitness :=
    exists_nullSet_of_countable_holderVersions
      (μ := μ)
      (X := X)
      (T := familyHorizonMetric (μ := μ) (X := X))
      (r := r)
      (Y := Y)
      hmod
      hr
      hY
  let N : Set Ω := Classical.choose patchWitness
  have hNZero : μ N = 0 := (Classical.choose_spec patchWitness).2.1
  have hPatch :
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        ∀ i j : FamilyIndexMetric (μ := μ) X, ∀ t : NNReal,
          t ≤ min (familyHorizonMetric (μ := μ) (X := X) i)
            (familyHorizonMetric (μ := μ) (X := X) j) →
            Y i t ω = Y j t ω :=
    (Classical.choose_spec patchWitness).2.2
  refine
    { default := default
      rBase := data.rBase
      YBase := data.YBase
      YWitness := data.YWitness
      N := N
      hrBasePos := data.hrBasePos
      hYBaseMod := data.hYBaseMod
      hYBaseHolder := data.hYBaseHolder
      hYWitnessHolder := data.hYWitnessHolder
      hBaseIndexLe := ?_
      hNZero := hNZero
      hModXtilde := ?_
      hPatch := ?_ }
  · intro t
    -- Proof comment: `baseIndexOfMetric t` is the ceiling horizon, which always contains `t`.
    change t ≤ (Nat.ceil (t : ℝ) : NNReal)
    exact_mod_cast Nat.le_ceil (t : ℝ)
  · intro t
    -- Proof comment: off the master null set, the patched metric process equals the baseline
    -- family member at the ceiling horizon, which is already a version of `X`.
    have hNae : ∀ᵐ ω ∂μ, ω ∉ N := by
      rw [ae_iff]
      simpa using hNZero
    have hceil : t ≤ (Nat.ceil (t : ℝ) : NNReal) := by
      exact_mod_cast Nat.le_ceil (t : ℝ)
    filter_upwards [hNae, data.hYBaseMod (Nat.ceil (t : ℝ)) t hceil] with ω hω hXt
    have hpatched :
        patchedProcessMetric (μ := μ) (X := X) default data.YBase data.YWitness N t ω =
          data.YBase (Nat.ceil (t : ℝ)) t ω := by
      simp [patchedProcessMetric, hω, familyVersionMetric, baseIndexOfMetric]
    exact hXt.trans hpatched.symm
  · intro ω hω i j t ht
    simpa [Y, HolderFamiliesDataMetric.toIndexedVersions] using hPatch hω i j t ht

/-- Finite-interval Kolmogorov bounds give a global modification by patching the baseline versions
on their integer horizons with agreement from the countable family of Hölder versions. -/
private noncomputable def exists_patchedProcessDataMetric
    {X : NNReal → Ω → E}
    (hbound :
      ∀ T : NNReal,
        ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C) :
    PatchedProcessDataMetric (μ := μ) X := by
  -- Proof comment: first package the finite-horizon metric families, then apply the one-time
  -- master patching construction.
  exact
    PatchedProcessDataMetric.ofHolderFamilies
      (HolderFamiliesDataMetric.ofKolmogorovBounds hbound)

/-- Outside the master null set, the patched metric process is already in
the baseline normal form indexed by `baseIndexOfMetric t`. -/
private lemma patchedProcessMetric_eq_familyVersion_baseIndex_offNull
    {X : NNReal → Ω → E}
    {default : E}
    {YBase : ℕ → NNReal → Ω → E}
    {YWitness : WitnessSlotMetric (μ := μ) X → NNReal → Ω → E}
    {N : Set Ω} {ω : Ω}
    (hω : ω ∉ N)
    (t : NNReal) :
    patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N t ω =
      familyVersionMetric (μ := μ) (X := X) YBase YWitness
        (baseIndexOfMetric (μ := μ) (X := X) t) t ω := by
  let _ : IsProbabilityMeasure μ := inferInstance
  let _ : CompleteSpace E := inferInstance
  let _ : SecondCountableTopology E := inferInstance
  -- Proof comment: the metric patch definition only branches on membership in the master null
  -- set.
  simp [patchedProcessMetric, hω]

/-- Outside the master null set, the patched metric process agrees with
any family member on that member's time interval. -/
private lemma patchedProcessMetric_eqOn_familyMember_offNull
    {X : NNReal → Ω → E}
    {default : E}
    {YBase : ℕ → NNReal → Ω → E}
    {YWitness : WitnessSlotMetric (μ := μ) X → NNReal → Ω → E}
    {N : Set Ω}
    (hBaseIndexLe :
      ∀ t : NNReal,
        t ≤ familyHorizonMetric (μ := μ) (X := X) (baseIndexOfMetric (μ := μ) (X := X) t))
    (hPatch :
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        ∀ i j : FamilyIndexMetric (μ := μ) X, ∀ t : NNReal,
          t ≤ min (familyHorizonMetric (μ := μ) (X := X) i)
            (familyHorizonMetric (μ := μ) (X := X) j) →
            familyVersionMetric (μ := μ) (X := X) YBase YWitness i t ω =
              familyVersionMetric (μ := μ) (X := X) YBase YWitness j t ω)
    {ω : Ω}
    (hω : ω ∉ N)
    (i : FamilyIndexMetric (μ := μ) X) :
    Set.EqOn
      (fun t : NNReal ↦ patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N t ω)
      (fun t : NNReal ↦ familyVersionMetric (μ := μ) (X := X) YBase YWitness i t ω)
      (Set.Icc (0 : NNReal) (familyHorizonMetric (μ := μ) (X := X) i)) := by
  -- Proof comment: normalize the patched process to its baseline branch and then use the overlap
  -- equality furnished by the master null-set construction.
  intro t ht
  calc
    patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N t ω =
        familyVersionMetric (μ := μ) (X := X) YBase YWitness
          (baseIndexOfMetric (μ := μ) (X := X) t) t ω :=
      patchedProcessMetric_eq_familyVersion_baseIndex_offNull (μ := μ) (X := X) hω t
    _ = familyVersionMetric (μ := μ) (X := X) YBase YWitness i t ω :=
      hPatch hω (baseIndexOfMetric (μ := μ) (X := X) t) i t <|
        le_min (hBaseIndexLe t) ht.2

/-- Outside the master null set, the patched metric process is locally
`γ`-Hölder once an admissible finite-horizon witness exponent is chosen. -/
private lemma locallyHolderWith_patchedProcessMetric
    {X : NNReal → Ω → E}
    {default : E}
    {YBase : ℕ → NNReal → Ω → E}
    {YWitness : WitnessSlotMetric (μ := μ) X → NNReal → Ω → E}
    {N : Set Ω}
    (hBaseIndexLe :
      ∀ t : NNReal,
        t ≤ familyHorizonMetric (μ := μ) (X := X) (baseIndexOfMetric (μ := μ) (X := X) t))
    (hPatch :
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        ∀ i j : FamilyIndexMetric (μ := μ) X, ∀ t : NNReal,
          t ≤ min (familyHorizonMetric (μ := μ) (X := X) i)
            (familyHorizonMetric (μ := μ) (X := X) j) →
            familyVersionMetric (μ := μ) (X := X) YBase YWitness i t ω =
              familyVersionMetric (μ := μ) (X := X) YBase YWitness j t ω)
    (hYWitnessHolder :
      ∀ w : WitnessSlotMetric (μ := μ) X, ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K (positiveRatExponent w.1.2)
          (fun t : NNReal ↦ YWitness w t ω) (Set.Icc (0 : NNReal) w.1.1))
    {γ : ℝ≥0}
    (hγ0 : 0 < γ)
    (hAdmissible :
      ∀ T : NNReal,
        ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C ∧ (γ : ℝ) < β / α)
    {ω : Ω}
    (hω : ω ∉ N)
    (t : NNReal) :
    LocallyHolderWith γ
      (fun s : NNReal ↦ patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N s ω) := by
  let _ := t
  intro x
  let n : ℕ := Nat.ceil (x : ℝ) + 1
  have hxlt : x < (n : NNReal) := by
    -- Proof comment: the witness horizon is chosen strictly above the current time.
    have hxceil : x ≤ (Nat.ceil (x : ℝ) : NNReal) := by
      exact_mod_cast Nat.le_ceil (x : ℝ)
    have hceilSucc : (Nat.ceil (x : ℝ) : NNReal) < n := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil (x : ℝ))
    exact lt_of_le_of_lt hxceil hceilSucc
  rcases hAdmissible (n : NNReal) with ⟨α, β, C, hKol, hγlt⟩
  obtain ⟨q, hγq, hqβ⟩ := exists_rat_btwn hγlt
  have hγ0R : 0 < (γ : ℝ) := by
    exact_mod_cast hγ0
  have hq0R : 0 < (q : ℝ) := lt_trans hγ0R hγq
  have hq0 : 0 < q := by
    exact_mod_cast hq0R
  let qPos : PositiveRatExponent := ⟨q, by exact_mod_cast hq0⟩
  let w : WitnessSlotMetric (μ := μ) X :=
    ⟨(n, qPos), ⟨α, β, C, hKol, hqβ⟩⟩
  rcases hYWitnessHolder w ω with ⟨Kq, hKq⟩
  have hγleq : γ ≤ positiveRatExponent qPos := by
    exact_mod_cast le_of_lt hγq
  rcases
    HolderOnWith.exists_holderOnWith_of_le
      (f := fun s : NNReal ↦ YWitness w s ω)
      (r := positiveRatExponent w.1.2)
      (s := γ)
      (A := Set.Icc (0 : NNReal) w.1.1)
      ⟨Kq, hKq⟩
      hγleq
      (Metric.isBounded_Icc (0 : NNReal) w.1.1) with
    ⟨Kγ, hKγ⟩
  have hEqOn :=
    patchedProcessMetric_eqOn_familyMember_offNull
      (μ := μ)
      (X := X)
      (default := default)
      (YBase := YBase)
      (YWitness := YWitness)
      (N := N)
      hBaseIndexLe
      hPatch
      hω
      (Sum.inr w)
  refine ⟨Set.Iio (n : NNReal), Iio_mem_nhds hxlt, Kγ, ?_⟩
  intro s hs u hu
  -- Proof comment: on the neighborhood `Iio n`, the patched process agrees with the chosen
  -- witness path, so the interval Hölder estimate transfers directly.
  have hsIcc : s ∈ Set.Icc (0 : NNReal) w.1.1 := ⟨zero_le, hs.le⟩
  have huIcc : u ∈ Set.Icc (0 : NNReal) w.1.1 := ⟨zero_le, hu.le⟩
  have hsEq :
      patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N s ω = YWitness w s ω := by
    simpa [familyVersionMetric, familyHorizonMetric] using hEqOn hsIcc
  have huEq :
      patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N u ω = YWitness w u ω := by
    simpa [familyVersionMetric, familyHorizonMetric] using hEqOn huIcc
  simpa [hsEq, huEq] using hKγ s hsIcc u huIcc

/-- The deterministic Hölder event for a finite-horizon metric witness can
be transferred to the patched global process outside the master overlap null set. -/
private lemma exists_deterministicHolderConstant_of_patchedProcessMetric
    {X : NNReal → Ω → E}
    {default : E}
    {YBase : ℕ → NNReal → Ω → E}
    {YWitness : WitnessSlotMetric (μ := μ) X → NNReal → Ω → E}
    {N : Set Ω}
    {rBase : ℕ → ℝ≥0}
    (hNZero : μ N = 0)
    (hBaseIndexLe :
      ∀ t : NNReal,
        t ≤ familyHorizonMetric (μ := μ) (X := X) (baseIndexOfMetric (μ := μ) (X := X) t))
    (hrBasePos : ∀ n : ℕ, 0 < rBase n)
    (hYBaseMod :
      ∀ n : ℕ, ∀ t : NNReal, t ≤ n → X t =ᵐ[μ] YBase n t)
    (hYBaseHolder :
      ∀ n : ℕ, ∀ ω : Ω, ∃ K : ℝ≥0,
        HolderOnWith K (rBase n) (fun t : NNReal ↦ YBase n t ω) (Set.Icc (0 : NNReal) n))
    (hPatch :
      ∀ ⦃ω : Ω⦄, ω ∉ N →
        ∀ i j : FamilyIndexMetric (μ := μ) X, ∀ t : NNReal,
          t ≤ min (familyHorizonMetric (μ := μ) (X := X) i)
            (familyHorizonMetric (μ := μ) (X := X) j) →
            familyVersionMetric (μ := μ) (X := X) YBase YWitness i t ω =
              familyVersionMetric (μ := μ) (X := X) YBase YWitness j t ω)
    {T α β C γ : ℝ≥0}
    (hKol : IsKolmogorovProcessOnIcc μ X T α β C)
    (hγ0 : 0 < γ)
    (hγlt : (γ : ℝ) < β / α)
    (ε : ℝ)
    (hε : 0 < ε) :
    ∃ K : ℝ≥0,
      ENNReal.ofReal (1 - ε) ≤
        μ {
          ω |
            HolderOnWith K γ
              (fun t : NNReal ↦ patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N t ω)
              (Set.Icc (0 : NNReal) T)
        } := by
  let n : ℕ := Nat.ceil (T : ℝ)
  have hTceil : T ≤ (n : NNReal) := by
    exact_mod_cast Nat.le_ceil (T : ℝ)
  rcases
    IsKolmogorovProcessOnIcc.exists_holderModification_metric
      (μ := μ)
      (X := X)
      (T := T)
      (α := α)
      (β := β)
      (C := C)
      (q := γ)
      hKol
      hγ0
      hγlt with
    ⟨YT, hYTMod, hYTHolder⟩
  rcases
    exists_holderConstant_of_pathwise_holderOnWith
      (μ := μ)
      (Y := YT)
      (q := γ)
      (γ := γ)
      (Metric.isBounded_Icc (0 : NNReal) T)
      le_rfl
      hYTHolder
      ε
      hε with
    ⟨K, hK⟩
  have hmin : min (n : NNReal) T = T := min_eq_right hTceil
  rcases
    indistinguishable_on_overlap_of_holderVersions
      (μ := μ)
      (X := X)
      (Y := YBase n)
      (Z := YT)
      (S := n)
      (T := T)
      (rY := rBase n)
      (rZ := γ)
      (hXY := hYBaseMod n)
      (hXZ := hYTMod)
      (hrY := hrBasePos n)
      (hrZ := hγ0)
      (hY := hYBaseHolder n)
      (hZ := hYTHolder) with
    ⟨Noverlap, _, hNoverlapZero, hNoverlapSub⟩
  have hBaseFreshEq :
      ∀ ⦃ω : Ω⦄, ω ∉ Noverlap →
        Set.EqOn (fun t : NNReal ↦ YBase n t ω) (fun t : NNReal ↦ YT t ω)
          (Set.Icc (0 : NNReal) T) := by
    intro ω hω t ht
    by_contra hneq
    exact hω <|
      hNoverlapSub ⟨t, by simpa only [hmin] using ht⟩ hneq
  have hUnionZero : μ (N ∪ Noverlap) = 0 := measure_union_null hNZero hNoverlapZero
  have hEq :
      ∀ ⦃ω : Ω⦄, ω ∉ N ∪ Noverlap →
        Set.EqOn
          (fun t : NNReal ↦ YT t ω)
          (fun t : NNReal ↦
            patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N t ω)
          (Set.Icc (0 : NNReal) T) := by
    intro ω hω t ht
    have hωN : ω ∉ N := fun hNmem ↦ hω (Or.inl hNmem)
    have hωOverlap : ω ∉ Noverlap := fun hNmem ↦ hω (Or.inr hNmem)
    have hPatchBase :=
      patchedProcessMetric_eqOn_familyMember_offNull
        (μ := μ)
        (X := X)
        (default := default)
        (YBase := YBase)
        (YWitness := YWitness)
        (N := N)
        hBaseIndexLe
        hPatch
        hωN
        (Sum.inl n)
    have hPatchBaseAt :
        patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N t ω = YBase n t ω := by
      simpa [familyVersionMetric, familyHorizonMetric] using hPatchBase ⟨ht.1, ht.2.trans hTceil⟩
    have hBaseFreshAt : YBase n t ω = YT t ω := hBaseFreshEq hωOverlap ht
    exact hBaseFreshAt.symm.trans hPatchBaseAt.symm
  have hEventEq :=
    holderEvent_aeEq_of_eqOn_offNull
      (μ := μ)
      (Y := YT)
      (Z := patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N)
      (s := Set.Icc (0 : NNReal) T)
      (K := K)
      (γ := γ)
      (N := N ∪ Noverlap)
      hUnionZero
      hEq
  refine ⟨K, ?_⟩
  calc
    ENNReal.ofReal (1 - ε) ≤
        μ {ω | HolderOnWith K γ (fun t : NNReal ↦ YT t ω) (Set.Icc (0 : NNReal) T)} := hK
    _ =
        μ {
          ω |
            HolderOnWith K γ
              (fun t : NNReal ↦ patchedProcessMetric (μ := μ) (X := X) default YBase YWitness N t ω)
              (Set.Icc (0 : NNReal) T)
        } := by
          simpa using measure_congr hEventEq

-- Proof sketch: on each finite interval `[0,T]`, build countably many metric-valued Hölder
-- versions at baseline and rational witness exponents, patch them outside one master null set,
-- and then transfer both the local Hölder and deterministic-event conclusions from the finite
-- witnesses to the patched process.
omit [CompleteSpace E] [SecondCountableTopology E]

/-- For a process on a probability space taking values in a complete second-countable metric
space, Kolmogorov bounds on all finite intervals `[0,T]` give a single modification. Each of its
paths is locally `γ`-Hölder for every positive exponent admissible on all horizons. On each fixed
interval, for every positive exponent allowed by that interval's bound and every `ε > 0`, the
same modification admits a deterministic Hölder constant with probability at least `1 - ε`. -/
public theorem exists_locallyHolderModification
    (μ : Measure Ω) [IsProbabilityMeasure μ] [CompleteSpace E] [SecondCountableTopology E]
    (X : NNReal → Ω → E)
    (hbound :
      ∀ T : NNReal,
        ∃ α β C : ℝ≥0, IsKolmogorovProcessOnIcc μ X T α β C) :
    ∃ Xtilde : NNReal → Ω → E,
      AreModifications μ X Xtilde ∧
        (∀ γ : ℝ≥0, 0 < γ →
          (∀ T : NNReal, ∃ α β C : ℝ≥0,
            IsKolmogorovProcessOnIcc μ X T α β C ∧ (γ : ℝ) < β / α) →
          ∀ ω : Ω, LocallyHolderWith γ (fun t : NNReal ↦ Xtilde t ω)) ∧
        ∀ (T α β C γ : ℝ≥0),
          IsKolmogorovProcessOnIcc μ X T α β C →
          0 < γ →
          (γ : ℝ) < β / α →
          ∀ ε : ℝ, 0 < ε → ∃ K : ℝ≥0,
            ENNReal.ofReal (1 - ε) ≤
              μ {ω | HolderOnWith K γ (fun t : NNReal ↦ Xtilde t ω) (Set.Icc (0 : NNReal) T)} := by
  let data := exists_patchedProcessDataMetric (μ := μ) (X := X) hbound
  refine ⟨data.toProcess, data.hModXtilde, ?_⟩
  constructor
  · intro γ hγ0 hAdmissible ω
    by_cases hω : ω ∈ data.N
    · -- Proof comment: on the exceptional null set, the patched path is constant at the chosen
      -- fallback value.
      intro x
      refine ⟨Set.univ, Filter.univ_mem, 0, ?_⟩
      intro s _ t _
      simp [PatchedProcessDataMetric.toProcess, patchedProcessMetric, hω]
    · -- Proof comment: off the master null set, use the witness-family transfer lemma.
      simpa [PatchedProcessDataMetric.toProcess] using
        locallyHolderWith_patchedProcessMetric
          (μ := μ)
          (X := X)
          (default := data.default)
          (YBase := data.YBase)
          (YWitness := data.YWitness)
          (N := data.N)
          data.hBaseIndexLe
          data.hPatch
          data.hYWitnessHolder
          hγ0
          hAdmissible
          hω
          0
  · intro T α β C γ hKol hγ0 hγlt ε hε
    -- Proof comment: the deterministic Hölder event estimate is the finite-horizon transfer lemma
    -- applied to the packaged metric patched process.
    simpa [PatchedProcessDataMetric.toProcess] using
      exists_deterministicHolderConstant_of_patchedProcessMetric
        (μ := μ)
        (X := X)
        (default := data.default)
        (YBase := data.YBase)
        (YWitness := data.YWitness)
        (N := data.N)
        (rBase := data.rBase)
        data.hNZero
        data.hBaseIndexLe
        data.hrBasePos
        data.hYBaseMod
        data.hYBaseHolder
        data.hPatch
        hKol
        hγ0
        hγlt
        ε
        hε

end MetricPatchedProcess

end ProbabilityTheory
