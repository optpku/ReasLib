module

public import ReasLib.Probability.Process.DyadicPartition
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped ENNReal Topology

noncomputable section

variable {P : ℕ → ℕ → NNReal}

/-- The `n`-th partition sum defining the `p`-variation of a path on `[0, T]` along the
admissible partition sequence `P`. -/
noncomputable def partitionPVariationSum
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (p : ℝ) (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (partitionBoundIndex P n T)) fun k ↦
    Real.rpow
      (|G (partitionNextPointUpTo P n k T) - G (P n k)|)
      p

/-- The `n`-th partition sum defining quadratic covariation on `[0, T]` along the admissible
partition sequence `P`. -/
noncomputable def partitionQuadraticCovariationSum
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (F G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum (Finset.range (partitionBoundIndex P n T)) fun k ↦
    (F (partitionNextPointUpTo P n k T) - F (P n k)) *
      (G (partitionNextPointUpTo P n k T) - G (P n k))

/-- `V` is a `p`-variation process for `G` along the admissible partition
sequence `P` when the partition sums converge pointwise to `V`. -/
def HasPVariationAlongPartition
    (p : ℝ) (G : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (V : NNReal → ℝ) : Prop :=
  ∀ T : NNReal, Tendsto (partitionPVariationSum P p G T) atTop (nhds (V T))

namespace HasPVariationAlongPartition

/-- A `p`-variation process along `P` carries the defining convergence at each fixed time. -/
theorem tendsto_partition_sum
    [IsAdmissiblePartitionSequence P] {p : ℝ} {G : ContinuousMap NNReal ℝ} {V : NNReal → ℝ}
    (hV : HasPVariationAlongPartition p G P V) (T : NNReal) :
    Tendsto (partitionPVariationSum P p G T) atTop (nhds (V T)) :=
  hV T

end HasPVariationAlongPartition

/-- `V` is the square variation `⟨G⟩` along `P` when it is the
`2`-variation process of `G` along `P`. -/
abbrev HasSquareVariationAlongPartition
    (G : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (V : NNReal → ℝ) : Prop :=
  HasPVariationAlongPartition 2 G P V

namespace HasSquareVariationAlongPartition

/-- A square-variation process along `P` carries the defining convergence at each fixed time. -/
theorem tendsto_partition_sum
    [IsAdmissiblePartitionSequence P] {G : ContinuousMap NNReal ℝ} {V : NNReal → ℝ}
    (hV : HasSquareVariationAlongPartition G P V) (T : NNReal) :
    Tendsto (partitionPVariationSum P 2 G T) atTop (nhds (V T)) :=
  hV T

end HasSquareVariationAlongPartition

/-- A continuous path has continuous square variation along `P` if it admits a continuous
square-variation path along `P`. -/
def HasContinuousSquareVariationAlongPartition
    (G : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P] : Prop :=
  ∃ V : ContinuousMap NNReal ℝ, HasSquareVariationAlongPartition G P V

/-- The class `𝒞_qv^P` consists of continuous paths whose square variation
along `P` is represented by a continuous path. -/
def 𝒞_qvAlong
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P] : Set (ContinuousMap NNReal ℝ) :=
  fun G ↦ HasContinuousSquareVariationAlongPartition G P

/-- Membership in `𝒞_qvAlong P` is equivalent to admitting a continuous square-variation path. -/
theorem mem_𝒞_qvAlong_iff
    [IsAdmissiblePartitionSequence P] (G : ContinuousMap NNReal ℝ) :
    G ∈ 𝒞_qvAlong P ↔ HasContinuousSquareVariationAlongPartition G P :=
  Iff.rfl

/-- `covFG` is a quadratic covariation process for `F` and `G` along the
admissible partition sequence `P` when the mixed partition sums converge pointwise to `covFG`. -/
def HasQuadraticCovariationAlongPartition
    (F G : ContinuousMap NNReal ℝ) (P : ℕ → ℕ → NNReal)
    [IsAdmissiblePartitionSequence P] (covFG : NNReal → ℝ) : Prop :=
  ∀ T : NNReal, Tendsto (partitionQuadraticCovariationSum P F G T) atTop (nhds (covFG T))

namespace HasQuadraticCovariationAlongPartition

/-- A quadratic covariation process along `P` carries the defining mixed-sum convergence at each
fixed time. -/
theorem tendsto_partition_sum
    [IsAdmissiblePartitionSequence P] {F G : ContinuousMap NNReal ℝ} {covFG : NNReal → ℝ}
    (hcovFG : HasQuadraticCovariationAlongPartition F G P covFG) (T : NNReal) :
    Tendsto (partitionQuadraticCovariationSum P F G T) atTop (nhds (covFG T)) :=
  hcovFG T

end HasQuadraticCovariationAlongPartition

/-- The `n`-th dyadic partition sum used to define the `p`-variation of a path on `[0, T]`. -/
noncomputable abbrev dyadic_p_variation_sum
    (p : ℝ) (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) : ℝ :=
  partitionPVariationSum TimePartition.dyadicPartitionSequence p G T n

/-- The `n`-th dyadic partition sum used to define quadratic covariation on `[0, T]`. -/
noncomputable abbrev dyadic_quadratic_covariation_sum
    (F G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) : ℝ :=
  partitionQuadraticCovariationSum TimePartition.dyadicPartitionSequence F G T n

/-- The pointwise `p`-variation relation for continuous paths along the dyadic partitions. -/
abbrev HasPVariationAlong (p : ℝ) (G : ContinuousMap NNReal ℝ) (V : NNReal → ℝ) : Prop :=
  HasPVariationAlongPartition p G TimePartition.dyadicPartitionSequence V

namespace HasPVariationAlong

/-- A dyadic `p`-variation process carries the defining convergence at each fixed time. -/
theorem tendsto_partition_sum
    {p : ℝ} {G : ContinuousMap NNReal ℝ} {V : NNReal → ℝ} (hV : HasPVariationAlong p G V) (T : NNReal) :
    Tendsto (dyadic_p_variation_sum p G T) atTop (nhds (V T)) :=
  hV T

end HasPVariationAlong

/-- The pointwise square-variation relation for continuous paths along the dyadic partitions. -/
abbrev HasSquareVariationAlong (G : ContinuousMap NNReal ℝ) (V : NNReal → ℝ) : Prop :=
  HasSquareVariationAlongPartition G TimePartition.dyadicPartitionSequence V

/-- A continuous path has continuous square variation along the dyadic partitions if it admits a
continuous square-variation path. -/
abbrev HasContinuousSquareVariation (G : ContinuousMap NNReal ℝ) : Prop :=
  HasContinuousSquareVariationAlongPartition G TimePartition.dyadicPartitionSequence

/-- The class `𝒞_qv` consists of continuous paths whose square variation
process is continuous in time along the dyadic partitions. -/
abbrev 𝒞_qv : Set (ContinuousMap NNReal ℝ) :=
  𝒞_qvAlong TimePartition.dyadicPartitionSequence

/-- Membership in `𝒞_qv` is equivalent to admitting a continuous square-variation path. -/
theorem mem_𝒞_qv_iff (G : ContinuousMap NNReal ℝ) :
    G ∈ 𝒞_qv ↔ HasContinuousSquareVariation G :=
  Iff.rfl

/-- The pointwise quadratic-covariation relation for continuous paths along the dyadic partitions. -/
abbrev HasQuadraticCovariationAlong
    (F G : ContinuousMap NNReal ℝ) (covFG : NNReal → ℝ) : Prop :=
  HasQuadraticCovariationAlongPartition F G TimePartition.dyadicPartitionSequence covFG

namespace HasQuadraticCovariationAlong

/-- A dyadic quadratic covariation process carries the defining mixed-sum convergence at each
fixed time. -/
theorem tendsto_partition_sum
    {F G : ContinuousMap NNReal ℝ} {covFG : NNReal → ℝ}
    (hcovFG : HasQuadraticCovariationAlong F G covFG) (T : NNReal) :
    Tendsto (dyadic_quadratic_covariation_sum F G T) atTop (nhds (covFG T)) :=
  hcovFG T

end HasQuadraticCovariationAlong

/-- The polarized difference of the squared increments of `a + b`
and `a - b` recovers the mixed product `a * b`. -/
private lemma PathVariation.polarizationTermIdentity (a b : ℝ) :
    ((Real.rpow |a + b| 2) - Real.rpow |a - b| 2) / 4 = a * b := by
  change (|a + b| ^ (2 : ℝ) - |a - b| ^ (2 : ℝ)) / 4 = a * b
  simp only [Real.rpow_two, sq_abs]
  ring

/-- The mixed partition sum is the polarization difference of the
square-variation sums of `F + G` and `F - G`. -/
lemma partitionQuadraticCovariationSum_eq_polarization
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    (F G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    partitionQuadraticCovariationSum P F G T n =
      ((partitionPVariationSum P 2 (F + G) T n) -
        (partitionPVariationSum P 2 (F - G) T n)) / 4 := by
  let s := Finset.range (partitionBoundIndex P n T)
  let addTerm : ℕ → ℝ := fun k ↦
    Real.rpow
      (|((F + G) (partitionNextPointUpTo P n k T)) - ((F + G) (P n k))|)
      2
  let subTerm : ℕ → ℝ := fun k ↦
    Real.rpow
      (|((F - G) (partitionNextPointUpTo P n k T)) - ((F - G) (P n k))|)
      2
  -- Rewrite each mixed increment by the scalar polarization identity.
  have hterm :
      ∀ k ∈ s,
        (F (partitionNextPointUpTo P n k T) - F (P n k)) *
            (G (partitionNextPointUpTo P n k T) - G (P n k)) =
          (addTerm k - subTerm k) / 4 := by
    intro k _
    simp only [addTerm, subTerm, ContinuousMap.add_apply, ContinuousMap.sub_apply]
    have hadd :
        (F (partitionNextPointUpTo P n k T) + G (partitionNextPointUpTo P n k T)) -
            (F (P n k) + G (P n k)) =
          (F (partitionNextPointUpTo P n k T) - F (P n k)) +
            (G (partitionNextPointUpTo P n k T) - G (P n k)) := by
      ring
    have hsub :
        (F (partitionNextPointUpTo P n k T) - G (partitionNextPointUpTo P n k T)) -
            (F (P n k) - G (P n k)) =
          (F (partitionNextPointUpTo P n k T) - F (P n k)) -
            (G (partitionNextPointUpTo P n k T) - G (P n k)) := by
      ring
    rw [hadd, hsub, PathVariation.polarizationTermIdentity]
  -- Sum the termwise identity and regroup the finite sums.
  calc
    partitionQuadraticCovariationSum P F G T n
        = Finset.sum s (fun k ↦ (addTerm k - subTerm k) / 4) := by
            unfold partitionQuadraticCovariationSum
            refine Finset.sum_congr rfl ?_
            intro k hk
            exact hterm k hk
    _ = (Finset.sum s addTerm - Finset.sum s subTerm) / 4 := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_mul]
    _ = (partitionPVariationSum P 2 (F + G) T n -
          partitionPVariationSum P 2 (F - G) T n) / 4 := by
      simp only [partitionPVariationSum, s, addTerm, subTerm]

section

open Set
open scoped BigOperators

/-- The dyadic square-variation sum of `F + G` expands into the two
square-variation sums plus twice the dyadic quadratic covariation sum. -/
lemma dyadic_p_variation_sum_two_add
    (F G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    dyadic_p_variation_sum 2 (F + G) T n =
      dyadic_p_variation_sum 2 F T n + 2 * dyadic_quadratic_covariation_sum F G T n +
        dyadic_p_variation_sum 2 G T n := by
  let N := partitionBoundIndex TimePartition.dyadicPartitionSequence n T
  let ΔF : ℕ → ℝ := fun k ↦
    F (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
      F (TimePartition.dyadicPartitionSequence n k)
  let ΔG : ℕ → ℝ := fun k ↦
    G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
      G (TimePartition.dyadicPartitionSequence n k)
  -- Proof comment: expand each dyadic increment of `F + G`, then regroup the finite sum into
  -- the `F`-, mixed-, and `G`-parts.
  rw [dyadic_p_variation_sum, partitionPVariationSum]
  calc
    Finset.sum (Finset.range N)
        (fun k ↦
          Real.rpow
            (|((F + G) (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T)) -
                ((F + G) (TimePartition.dyadicPartitionSequence n k))|)
            2) =
        Finset.sum (Finset.range N) (fun k ↦ (ΔF k + ΔG k) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          simp only [Real.rpow_eq_pow, Real.rpow_two, sq_abs]
          have hadd :
              (F (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) +
                  G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T)) -
                (F (TimePartition.dyadicPartitionSequence n k) +
                  G (TimePartition.dyadicPartitionSequence n k)) =
                ΔF k + ΔG k := by
            dsimp [ΔF, ΔG]
            ring
          rw [ContinuousMap.add_apply, ContinuousMap.add_apply, hadd]
    _ = Finset.sum (Finset.range N) (fun k ↦ (ΔF k) ^ 2 + 2 * (ΔF k * ΔG k) + (ΔG k) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          ring
    _ = (Finset.sum (Finset.range N) fun k ↦ (ΔF k) ^ 2) +
          2 * Finset.sum (Finset.range N) (fun k ↦ ΔF k * ΔG k) +
          Finset.sum (Finset.range N) (fun k ↦ (ΔG k) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ = dyadic_p_variation_sum 2 F T n + 2 * dyadic_quadratic_covariation_sum F G T n +
          dyadic_p_variation_sum 2 G T n := by
          simp [N, ΔF, ΔG, dyadic_p_variation_sum, dyadic_quadratic_covariation_sum,
            partitionPVariationSum, partitionQuadraticCovariationSum, sq_abs]

/-- The dyadic square-variation sum of `F - G` expands into the two
square-variation sums minus twice the dyadic quadratic covariation sum. -/
lemma dyadic_p_variation_sum_two_sub
    (F G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    dyadic_p_variation_sum 2 (F - G) T n =
      dyadic_p_variation_sum 2 F T n - 2 * dyadic_quadratic_covariation_sum F G T n +
        dyadic_p_variation_sum 2 G T n := by
  let N := partitionBoundIndex TimePartition.dyadicPartitionSequence n T
  let ΔF : ℕ → ℝ := fun k ↦
    F (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
      F (TimePartition.dyadicPartitionSequence n k)
  let ΔG : ℕ → ℝ := fun k ↦
    G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
      G (TimePartition.dyadicPartitionSequence n k)
  -- Proof comment: expand each dyadic increment of `F - G`, then regroup the finite sum into
  -- the `F`-, mixed-, and `G`-parts with the mixed term carrying the opposite sign.
  rw [dyadic_p_variation_sum, partitionPVariationSum]
  calc
    Finset.sum (Finset.range N)
        (fun k ↦
          Real.rpow
            (|((F - G) (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T)) -
                ((F - G) (TimePartition.dyadicPartitionSequence n k))|)
            2) =
        Finset.sum (Finset.range N) (fun k ↦ (ΔF k - ΔG k) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          simp only [Real.rpow_eq_pow, Real.rpow_two, sq_abs]
          have hsub :
              (F (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                  G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T)) -
                (F (TimePartition.dyadicPartitionSequence n k) -
                  G (TimePartition.dyadicPartitionSequence n k)) =
                ΔF k - ΔG k := by
            dsimp [ΔF, ΔG]
            ring
          rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, hsub]
    _ = Finset.sum (Finset.range N)
          (fun k ↦ (ΔF k) ^ 2 - 2 * (ΔF k * ΔG k) + (ΔG k) ^ 2) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          ring
    _ = Finset.sum (Finset.range N) (fun k ↦ (ΔF k) ^ 2 - 2 * (ΔF k * ΔG k)) +
          Finset.sum (Finset.range N) (fun k ↦ (ΔG k) ^ 2) := by
          rw [Finset.sum_add_distrib]
    _ = (Finset.sum (Finset.range N) fun k ↦ (ΔF k) ^ 2) -
          Finset.sum (Finset.range N) (fun k ↦ 2 * (ΔF k * ΔG k)) +
          Finset.sum (Finset.range N) (fun k ↦ (ΔG k) ^ 2) := by
          rw [Finset.sum_sub_distrib]
    _ = (Finset.sum (Finset.range N) fun k ↦ (ΔF k) ^ 2) -
          2 * Finset.sum (Finset.range N) (fun k ↦ ΔF k * ΔG k) +
          Finset.sum (Finset.range N) (fun k ↦ (ΔG k) ^ 2) := by
          rw [Finset.mul_sum]
    _ = dyadic_p_variation_sum 2 F T n - 2 * dyadic_quadratic_covariation_sum F G T n +
          dyadic_p_variation_sum 2 G T n := by
          simp [N, ΔF, ΔG, dyadic_p_variation_sum, dyadic_quadratic_covariation_sum,
            partitionPVariationSum, partitionQuadraticCovariationSum, sq_abs]

/-- Square-variation witnesses for `F`, `G`, and their quadratic
covariation combine into the canonical square-variation witness for `F + G`. -/
lemma HasSquareVariationAlong.add_of_covariation
    {F G : ContinuousMap NNReal ℝ} {brF brG covFG : NNReal → ℝ}
    (hF : HasSquareVariationAlong F brF)
    (hG : HasSquareVariationAlong G brG)
    (hFG : HasQuadraticCovariationAlong F G covFG) :
    HasSquareVariationAlong (F + G) (fun T ↦ brF T + 2 * covFG T + brG T) := by
  intro T
  have hFsum := HasSquareVariationAlongPartition.tendsto_partition_sum hF T
  have hGsum := HasSquareVariationAlongPartition.tendsto_partition_sum hG T
  have hFGsum := HasQuadraticCovariationAlong.tendsto_partition_sum hFG T
  -- Proof comment: rewrite the dyadic square sum of `F + G` into the sum of the three dyadic
  -- limits and then pass to the limit termwise.
  have hsum :
      Tendsto
        (fun n ↦
          dyadic_p_variation_sum 2 F T n + 2 * dyadic_quadratic_covariation_sum F G T n +
            dyadic_p_variation_sum 2 G T n)
        atTop
        (nhds (brF T + 2 * covFG T + brG T)) := by
    simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
      hFsum.add ((hFGsum.const_mul 2).add hGsum)
  convert hsum using 1
  ext n
  simpa [dyadic_p_variation_sum] using (dyadic_p_variation_sum_two_add F G T n)

/-- Square-variation witnesses for `F`, `G`, and their quadratic
covariation combine into the canonical square-variation witness for `F - G`. -/
lemma HasSquareVariationAlong.sub_of_covariation
    {F G : ContinuousMap NNReal ℝ} {brF brG covFG : NNReal → ℝ}
    (hF : HasSquareVariationAlong F brF)
    (hG : HasSquareVariationAlong G brG)
    (hFG : HasQuadraticCovariationAlong F G covFG) :
    HasSquareVariationAlong (F - G) (fun T ↦ brF T - 2 * covFG T + brG T) := by
  intro T
  have hFsum := HasSquareVariationAlongPartition.tendsto_partition_sum hF T
  have hGsum := HasSquareVariationAlongPartition.tendsto_partition_sum hG T
  have hFGsum := HasQuadraticCovariationAlong.tendsto_partition_sum hFG T
  -- Proof comment: rewrite the dyadic square sum of `F - G` into the same three dyadic limits
  -- with the mixed term carrying the opposite sign.
  have hsum :
      Tendsto
        (fun n ↦
          dyadic_p_variation_sum 2 F T n - 2 * dyadic_quadratic_covariation_sum F G T n +
            dyadic_p_variation_sum 2 G T n)
        atTop
        (nhds (brF T - 2 * covFG T + brG T)) := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm,
      mul_comm] using
      (hFsum.sub (hFGsum.const_mul 2)).add hGsum
  convert hsum using 1
  ext n
  simpa [dyadic_p_variation_sum] using (dyadic_p_variation_sum_two_sub F G T n)

/-- On `[s, t]`, the variation of a difference of monotone real-valued
processes is bounded by the sum of their endpoint increments. -/
private theorem eVariationOn.Icc_sub_le_of_monotone
    {G Gplus Gminus : NNReal → ℝ} (hG : G = Gplus - Gminus) (hGplus_mono : Monotone Gplus)
    (hGminus_mono : Monotone Gminus) {s t : NNReal} (_hst : s ≤ t) :
    eVariationOn G (Icc s t) ≤
      ENNReal.ofReal ((Gplus t - Gplus s) + (Gminus t - Gminus s)) := by
  have hEqOn : EqOn G (fun x ↦ Gplus x - Gminus x) (Icc s t) := by
    intro x hx
    simp [hG]
  rw [eVariationOn.eq_of_eqOn hEqOn]
  -- Proof comment: every partition increment of `Gplus - Gminus` is bounded by the sum of the
  -- nonnegative monotone increments of `Gplus` and `Gminus`, and those sums telescope.
  apply iSup_le
  rintro ⟨n, ⟨u, hu, us⟩⟩
  calc
    ∑ i ∈ Finset.range n, edist ((fun x ↦ Gplus x - Gminus x) (u (i + 1)))
        ((fun x ↦ Gplus x - Gminus x) (u i))
        ≤ ∑ i ∈ Finset.range n,
            ENNReal.ofReal
              ((Gplus (u (i + 1)) - Gplus (u i)) + (Gminus (u (i + 1)) - Gminus (u i))) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          have hplus_nonneg : 0 ≤ Gplus (u (i + 1)) - Gplus (u i) := by
            exact sub_nonneg_of_le (hGplus_mono (hu (Nat.le_succ i)))
          have hminus_nonneg : 0 ≤ Gminus (u (i + 1)) - Gminus (u i) := by
            exact sub_nonneg_of_le (hGminus_mono (hu (Nat.le_succ i)))
          rw [edist_dist, Real.dist_eq]
          refine ENNReal.ofReal_le_ofReal ?_
          let dplus := Gplus (u (i + 1)) - Gplus (u i)
          let dminus := Gminus (u (i + 1)) - Gminus (u i)
          have hdecomp :
              (fun x ↦ Gplus x - Gminus x) (u (i + 1)) -
                  (fun x ↦ Gplus x - Gminus x) (u i) =
                dplus + (-dminus) := by
            dsimp [dplus, dminus]
            ring
          rw [hdecomp]
          calc
            |dplus + (-dminus)| ≤ |dplus| + |-dminus| := abs_add_le _ _
            _ = dplus + dminus := by
              rw [abs_of_nonneg hplus_nonneg]
              rw [abs_of_nonpos (neg_nonpos.mpr hminus_nonneg)]
              ring
    _ = ENNReal.ofReal
          (∑ i ∈ Finset.range n,
            ((Gplus (u (i + 1)) - Gplus (u i)) + (Gminus (u (i + 1)) - Gminus (u i)))) := by
          rw [ENNReal.ofReal_sum_of_nonneg]
          intro i hi
          exact add_nonneg
            (sub_nonneg_of_le (hGplus_mono (hu (Nat.le_succ i))))
            (sub_nonneg_of_le (hGminus_mono (hu (Nat.le_succ i))))
    _ = ENNReal.ofReal
          ((Gplus (u n) - Gplus (u 0)) + (Gminus (u n) - Gminus (u 0))) := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub fun i ↦ Gplus (u i),
            Finset.sum_range_sub fun i ↦ Gminus (u i)]
    _ ≤ ENNReal.ofReal ((Gplus t - Gplus s) + (Gminus t - Gminus s)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact add_le_add
            (sub_le_sub (hGplus_mono (us n).2) (hGplus_mono (us 0).1))
            (sub_le_sub (hGminus_mono (us n).2) (hGminus_mono (us 0).1))

/-- Scaling a path by `c` scales its dyadic square-variation sum by
`c ^ 2`. -/
lemma dyadic_p_variation_sum_two_smul
    (c : ℝ) (F : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    dyadic_p_variation_sum 2 (c • F) T n = c ^ 2 * dyadic_p_variation_sum 2 F T n := by
  let N := partitionBoundIndex TimePartition.dyadicPartitionSequence n T
  let ΔF : ℕ → ℝ := fun k ↦
    F (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
      F (TimePartition.dyadicPartitionSequence n k)
  -- Proof comment: each dyadic increment scales by `c`, so each squared increment scales by
  -- `c ^ 2`, which factors out of the finite sum.
  rw [dyadic_p_variation_sum, partitionPVariationSum]
  calc
    Finset.sum (Finset.range N)
        (fun k ↦
          Real.rpow
            (|((c • F) (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T)) -
                ((c • F) (TimePartition.dyadicPartitionSequence n k))|)
            2) =
        Finset.sum (Finset.range N) (fun k ↦ (c * ΔF k) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp only [Real.rpow_eq_pow, Real.rpow_two, sq_abs]
      have hsmul :
          c * F (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
              c * F (TimePartition.dyadicPartitionSequence n k) =
            c * ΔF k := by
        dsimp [ΔF]
        ring
      simp only [ContinuousMap.smul_apply, smul_eq_mul, hsmul]
    _ = Finset.sum (Finset.range N) (fun k ↦ c ^ 2 * (ΔF k) ^ 2) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      ring
    _ = c ^ 2 * Finset.sum (Finset.range N) (fun k ↦ (ΔF k) ^ 2) := by
      rw [Finset.mul_sum]
    _ = c ^ 2 * dyadic_p_variation_sum 2 F T n := by
      simp [N, ΔF, dyadic_p_variation_sum, partitionPVariationSum, sq_abs]

/-- Scaling `F` and `G` by `a` and `b` scales the dyadic mixed sum by
`a * b`. -/
lemma dyadic_quadratic_covariation_sum_smul
    (a b : ℝ) (F G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    dyadic_quadratic_covariation_sum (a • F) (b • G) T n =
      (a * b) * dyadic_quadratic_covariation_sum F G T n := by
  let N := partitionBoundIndex TimePartition.dyadicPartitionSequence n T
  let ΔF : ℕ → ℝ := fun k ↦
    F (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
      F (TimePartition.dyadicPartitionSequence n k)
  let ΔG : ℕ → ℝ := fun k ↦
    G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
      G (TimePartition.dyadicPartitionSequence n k)
  -- Proof comment: the two scalar factors pull through each mixed increment and combine into
  -- the product `a * b`.
  rw [dyadic_quadratic_covariation_sum, partitionQuadraticCovariationSum]
  have hscaled :
      Finset.sum (Finset.range N)
          (fun k ↦
            ((a • F) (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                (a • F) (TimePartition.dyadicPartitionSequence n k)) *
              ((b • G) (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
                (b • G) (TimePartition.dyadicPartitionSequence n k)) ) =
        Finset.sum (Finset.range N) (fun k ↦ (a * ΔF k) * (b * ΔG k)) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hFsmul :
        a * F (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
            a * F (TimePartition.dyadicPartitionSequence n k) =
          a * ΔF k := by
      dsimp [ΔF]
      ring
    have hGsmul :
        b * G (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
            b * G (TimePartition.dyadicPartitionSequence n k) =
          b * ΔG k := by
      dsimp [ΔG]
      ring
    simp only [ContinuousMap.smul_apply, smul_eq_mul, hFsmul, hGsmul]
  calc
    Finset.sum (Finset.range N)
        (fun k ↦
          ((a • F) (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
              (a • F) (TimePartition.dyadicPartitionSequence n k)) *
            ((b • G) (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
              (b • G) (TimePartition.dyadicPartitionSequence n k))) =
        Finset.sum (Finset.range N) (fun k ↦ (a * ΔF k) * (b * ΔG k)) := hscaled
    _ = Finset.sum (Finset.range N) (fun k ↦ (a * b) * (ΔF k * ΔG k)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          ring
    _ = (a * b) * Finset.sum (Finset.range N) (fun k ↦ ΔF k * ΔG k) := by
          rw [Finset.mul_sum]
    _ = (a * b) * dyadic_quadratic_covariation_sum F G T n := by
          simp [N, ΔF, ΔG, dyadic_quadratic_covariation_sum, partitionQuadraticCovariationSum]

/-- Scaling a square-variation witness by `c` scales the bracket path by
`c ^ 2`. -/
lemma HasSquareVariationAlong.smul
    {F : ContinuousMap NNReal ℝ} {brF : NNReal → ℝ} (hF : HasSquareVariationAlong F brF) (c : ℝ) :
    HasSquareVariationAlong (c • F) (fun T ↦ c ^ 2 * brF T) := by
  intro T
  have hsum := HasSquareVariationAlongPartition.tendsto_partition_sum hF T
  -- Proof comment: rewrite each dyadic square sum after scaling and then pull the constant
  -- factor through the limit.
  convert hsum.const_mul (c ^ 2) using 1
  ext n
  simpa [dyadic_p_variation_sum] using (dyadic_p_variation_sum_two_smul c F T n)

/-- Scaling the two paths scales the quadratic-covariation witness by the
product of the two scalars. -/
lemma HasQuadraticCovariationAlong.smul
    {F G : ContinuousMap NNReal ℝ} {covFG : NNReal → ℝ}
    (hFG : HasQuadraticCovariationAlong F G covFG) (a b : ℝ) :
    HasQuadraticCovariationAlong (a • F) (b • G) (fun T ↦ (a * b) * covFG T) := by
  intro T
  have hsum := HasQuadraticCovariationAlong.tendsto_partition_sum hFG T
  -- Proof comment: rewrite the scaled mixed dyadic sum and then move the scalar factor outside
  -- the limit.
  convert hsum.const_mul (a * b) using 1
  ext n
  simpa [dyadic_quadratic_covariation_sum] using
    (dyadic_quadratic_covariation_sum_smul a b F G T n)

/-- The dyadic square-variation sum on the degenerate interval `[0,0]`
vanishes. -/
lemma dyadic_p_variation_sum_two_zero (H : ContinuousMap NNReal ℝ) (n : ℕ) :
    dyadic_p_variation_sum 2 H 0 n = 0 := by
  -- Proof comment: at time `0` the truncated dyadic partition has no nontrivial increment.
  rw [dyadic_p_variation_sum, partitionPVariationSum, TimePartition.dyadicPartitionBoundIndex_zero]
  simp

/-- Every dyadic square-variation witness starts from `0`. -/
lemma HasSquareVariationAlong.apply_zero
    {H : ContinuousMap NNReal ℝ} {brH : NNReal → ℝ} (hH : HasSquareVariationAlong H brH) :
    brH 0 = 0 := by
  -- Proof comment: compare the defining limit at time `0` with the identically vanishing dyadic
  -- square sums.
  have hlimH :
      Tendsto (dyadic_p_variation_sum 2 H 0) atTop (nhds (brH 0)) :=
    HasSquareVariationAlongPartition.tendsto_partition_sum hH 0
  have hlim0 :
      Tendsto (dyadic_p_variation_sum 2 H 0) atTop (nhds (0 : ℝ)) := by
    have hzero : dyadic_p_variation_sum 2 H 0 = fun _ ↦ (0 : ℝ) := by
      funext n
      exact dyadic_p_variation_sum_two_zero H n
    rw [hzero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlimH hlim0

/-- Every dyadic square-variation increment is nonnegative. -/
private lemma DyadicSquareVariation.increment_nonneg
    (H : ContinuousMap NNReal ℝ) (T : NNReal) (n k : ℕ) :
    0 ≤
      Real.rpow
        (|H (partitionNextPointUpTo TimePartition.dyadicPartitionSequence n k T) -
            H (TimePartition.dyadicPartitionSequence n k)|)
        2 := by
  -- Proof comment: for exponent `2`, the dyadic square-variation term is an ordinary square.
  exact Real.rpow_nonneg (abs_nonneg _) _

/-- The full dyadic square-sum only counts partition intervals whose
right endpoint is already at most `T`. -/
noncomputable def DyadicSquareVariation.fullSum
    (H : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) : ℝ :=
  Finset.sum
    (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n T))
    (fun k ↦
      if TimePartition.dyadicPartitionSequence n (k + 1) ≤ T then
        Real.rpow
          (|H (TimePartition.dyadicPartitionSequence n (k + 1)) -
              H (TimePartition.dyadicPartitionSequence n k)|)
          2
      else 0)

/-- The full dyadic square-sum is monotone in the terminal time `T`. -/
lemma DyadicSquareVariation.fullSum_monotone
    (H : ContinuousMap NNReal ℝ) (n : ℕ) :
    Monotone (fun T ↦ DyadicSquareVariation.fullSum H T n) := by
  intro s t hst
  let term : NNReal → ℕ → ℝ := fun T k ↦
    if TimePartition.dyadicPartitionSequence n (k + 1) ≤ T then
      Real.rpow
        (|H (TimePartition.dyadicPartitionSequence n (k + 1)) -
            H (TimePartition.dyadicPartitionSequence n k)|)
        2
    else 0
  have hterm_nonneg (T : NNReal) (k : ℕ) : 0 ≤ term T k := by
    dsimp only [term]
    split
    · exact Real.rpow_nonneg (abs_nonneg _) _
    · exact le_rfl
  have hsubset :
      Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n s) ⊆
        Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n t) :=
    Finset.range_subset_range.2 (TimePartition.dyadicPartitionBoundIndex_monotone n hst)
  calc
    DyadicSquareVariation.fullSum H s n
        = Finset.sum
            (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n s))
            (term s) := by
              simp [DyadicSquareVariation.fullSum, term]
    _ ≤ Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n s))
          (term t) := by
      -- Proof comment: on the common initial range, enlarging the terminal time can only switch
      -- zero summands to the corresponding square term.
      refine Finset.sum_le_sum ?_
      intro k hk
      by_cases hs' : TimePartition.dyadicPartitionSequence n (k + 1) ≤ s
      · have ht' : TimePartition.dyadicPartitionSequence n (k + 1) ≤ t :=
          le_trans hs' hst
        simp only [if_pos hs', if_pos ht', le_refl]
      · simpa only [term, if_neg hs'] using hterm_nonneg t k
    _ ≤ Finset.sum
          (Finset.range (partitionBoundIndex TimePartition.dyadicPartitionSequence n t))
          (term t) := by
      -- Proof comment: extending the range adds only nonnegative square terms.
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by
        intro k hk hknot
        exact hterm_nonneg t k)
    _ = DyadicSquareVariation.fullSum H t n := by
      simp [DyadicSquareVariation.fullSum, term]

/-- Replacing the clipped terminal dyadic increment by `0` changes the
dyadic square-variation sum by at most the square of the last boundary increment. -/
lemma DyadicSquareVariation.sub_fullSum_le_boundary
    (H : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    0 ≤ dyadic_p_variation_sum 2 H T n - DyadicSquareVariation.fullSum H T n ∧
      dyadic_p_variation_sum 2 H T n - DyadicSquareVariation.fullSum H T n ≤
        (H T - H (TimePartition.dyadicBoundaryPoint T n)) ^ 2 := by
  let P := TimePartition.dyadicPartitionSequence
  let core : ℕ → ℝ := fun j ↦ Real.rpow (|H (P n (j + 1)) - H (P n j)|) 2
  rcases Nat.eq_zero_or_pos (partitionBoundIndex P n T) with hidx | hidx
  · -- Proof comment: if the truncation index is `0`, both sums are empty and the boundary point is
    -- exactly `0 = T`.
    have hT0 : T = 0 := by
      have hle0 : T ≤ P n 0 := by
        simpa [hidx] using le_partitionBoundIndex_time P n T
      have hle0' : T ≤ 0 := by
        simpa [P, TimePartition.dyadicPartitionSequence] using hle0
      exact le_antisymm hle0' bot_le
    subst hT0
    simp [dyadic_p_variation_sum_two_zero, DyadicSquareVariation.fullSum,
      TimePartition.dyadicBoundaryPoint, TimePartition.dyadicPartitionBoundIndex_zero,
      TimePartition.dyadicPartitionSequence]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, partitionBoundIndex P n T = k + 1 :=
      ⟨partitionBoundIndex P n T - 1, (Nat.sub_add_cancel hidx).symm⟩
    have hk_lt :
        k < partitionBoundIndex P n T := by
      rw [hk]
      exact Nat.lt_succ_self k
    have hT_le_next : T ≤ P n (k + 1) := by
      simpa [hk] using le_partitionBoundIndex_time P n T
    have hboundary :
        TimePartition.dyadicBoundaryPoint T n = P n k := by
      simp [TimePartition.dyadicBoundaryPoint, hk, P]
    have hboundary_sq :
        Real.rpow (|H T - H (P n k)|) 2 =
          (H T - H (TimePartition.dyadicBoundaryPoint T n)) ^ 2 := by
      rw [hboundary]
      simp [sq_abs]
    have hdyadic :
        dyadic_p_variation_sum 2 H T n =
          Finset.sum (Finset.range k) core +
            (H T - H (TimePartition.dyadicBoundaryPoint T n)) ^ 2 := by
      -- Proof comment: split off the final truncated increment at index `k`; earlier intervals are
      -- fully contained in `[0,T]`.
      rw [dyadic_p_variation_sum, partitionPVariationSum, hk, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro j hj
        have hj_succ_lt : j + 1 < partitionBoundIndex P n T := by
          simpa [hk] using Nat.succ_lt_succ (Finset.mem_range.mp hj)
        have hj_time : P n (j + 1) < T :=
          (lt_partitionBoundIndex_iff P n (j + 1) T).mp hj_succ_lt
        rw [partitionNextPointUpTo, min_eq_left (le_of_lt hj_time)]
      · rw [partitionNextPointUpTo, min_eq_right hT_le_next, hboundary_sq]
    have hfull :
        DyadicSquareVariation.fullSum H T n =
          Finset.sum (Finset.range k) core +
            (if P n (k + 1) ≤ T then
              Real.rpow (|H (P n (k + 1)) - H (P n k)|) 2
            else 0) := by
      -- Proof comment: the full sum has the same initial block, followed by the final untruncated
      -- interval only when its right endpoint has already reached `T`.
      rw [DyadicSquareVariation.fullSum, hk, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl ?_
        intro j hj
        have hj_succ_lt : j + 1 < partitionBoundIndex P n T := by
          simpa [hk] using Nat.succ_lt_succ (Finset.mem_range.mp hj)
        have hj_time : P n (j + 1) < T :=
          (lt_partitionBoundIndex_iff P n (j + 1) T).mp hj_succ_lt
        rw [if_pos (le_of_lt hj_time)]
    by_cases hlast : P n (k + 1) ≤ T
    · have hlast_eq : P n (k + 1) = T := le_antisymm hlast hT_le_next
      have hlast_sq :
          Real.rpow (|H (P n (k + 1)) - H (P n k)|) 2 =
            (H T - H (TimePartition.dyadicBoundaryPoint T n)) ^ 2 := by
        rw [hlast_eq, hboundary]
        simp [sq_abs]
      rw [hdyadic, hfull, if_pos hlast, hlast_sq]
      constructor
      · simp
      · nlinarith [sq_nonneg (H T - H (TimePartition.dyadicBoundaryPoint T n))]
    · rw [hdyadic, hfull, if_neg hlast, add_zero]
      constructor
      · nlinarith [sq_nonneg (H T - H (TimePartition.dyadicBoundaryPoint T n))]
      · nlinarith

/-- The full dyadic square-sums have the same limit as the clipped
dyadic square-variation sums. -/
lemma HasSquareVariationAlong.tendsto_fullSum
    {H : ContinuousMap NNReal ℝ} {brH : NNReal → ℝ} (hH : HasSquareVariationAlong H brH) (T : NNReal) :
    Tendsto (DyadicSquareVariation.fullSum H T) atTop (nhds (brH T)) := by
  have hboundary_eval :
      Tendsto (fun n ↦ H (TimePartition.dyadicBoundaryPoint T n)) atTop (nhds (H T)) :=
    H.continuous.continuousAt.tendsto.comp (TimePartition.tendsto_dyadicBoundaryPoint T)
  have hboundary_sq :
      Tendsto (fun n ↦ (H T - H (TimePartition.dyadicBoundaryPoint T n)) ^ 2)
        atTop (nhds 0) := by
    -- Proof comment: continuity of `H` turns convergence of the boundary point into vanishing of
    -- the boundary increment, and squaring preserves the zero limit.
    have hsub :
        Tendsto (fun n ↦ H T - H (TimePartition.dyadicBoundaryPoint T n)) atTop (nhds 0) := by
      have hconst : Tendsto (fun _ : ℕ ↦ H T) atTop (nhds (H T)) := tendsto_const_nhds
      simpa using hconst.sub hboundary_eval
    simpa using hsub.pow 2
  have herror :
      Tendsto
        (fun n ↦ dyadic_p_variation_sum 2 H T n - DyadicSquareVariation.fullSum H T n)
        atTop
        (nhds 0) := by
    -- Proof comment: the correction term is trapped between `0` and the boundary square.
    refine
      squeeze_zero
        (fun n ↦ (DyadicSquareVariation.sub_fullSum_le_boundary H T n).1)
        (fun n ↦ (DyadicSquareVariation.sub_fullSum_le_boundary H T n).2)
        hboundary_sq
  have hsum :
      Tendsto (dyadic_p_variation_sum 2 H T) atTop (nhds (brH T)) :=
    HasSquareVariationAlongPartition.tendsto_partition_sum hH T
  have hfull :
      Tendsto
        (fun n ↦
          dyadic_p_variation_sum 2 H T n -
            (dyadic_p_variation_sum 2 H T n - DyadicSquareVariation.fullSum H T n))
        atTop
        (nhds (brH T - 0)) :=
    hsum.sub herror
  simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hfull

/-- A dyadic square-variation witness starts from `0` and is
monotone in time. -/
lemma HasSquareVariationAlong.zero_and_monotone
    {H : ContinuousMap NNReal ℝ} {brH : NNReal → ℝ} (hH : HasSquareVariationAlong H brH) :
    brH 0 = 0 ∧ Monotone brH := by
  refine ⟨HasSquareVariationAlong.apply_zero hH, ?_⟩
  intro s t hst
  -- Proof comment: compare the two monotone full-sum approximations pointwise and pass to the
  -- limit using the shared convergence theorem.
  exact
    le_of_tendsto_of_tendsto'
      (HasSquareVariationAlong.tendsto_fullSum hH s)
      (HasSquareVariationAlong.tendsto_fullSum hH t)
      (fun n ↦ DyadicSquareVariation.fullSum_monotone H n hst)

/-- Scaling a real-valued path by `a` scales its total variation by at
most `|a|`. -/
private lemma eVariationOn.Icc_const_mul_le
    {f : NNReal → ℝ} {a : ℝ} {T : NNReal} :
    eVariationOn (fun t ↦ a * f t) (Icc 0 T) ≤
      (‖a‖₊ : ℝ≥0∞) * eVariationOn f (Icc 0 T) := by
  -- Proof comment: scalar multiplication on `ℝ` is Lipschitz with constant `‖a‖`, so compose
  -- the variation of `f` with that Lipschitz map.
  exact ((lipschitzWith_smul (β := ℝ) a).lipschitzOnWith.comp_eVariationOn_le
      (g := f) (s := Icc 0 T) (mapsTo_univ f _))

/-- The `ENNReal` norm of `1 / 4` agrees with `ENNReal.ofReal (1 / 4)`. -/
private lemma HasQuadraticCovariationAlong.enorm_one_quarter :
    (‖(1 / 4 : ℝ)‖₊ : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
  rw [show (‖(1 / 4 : ℝ)‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖(1 / 4 : ℝ)‖ by
    exact (ofReal_norm (1 / 4 : ℝ)).symm]
  norm_num

/-- After reciprocal rescaling of `F` and `G`, the variation of the
covariation path is bounded by the corresponding weighted endpoint sum. -/
private lemma HasQuadraticCovariationAlong.eVariationOn_le_weighted_sum
    {F G : ContinuousMap NNReal ℝ} {brF brG covFG : NNReal → ℝ}
    (hF : HasSquareVariationAlong F brF)
    (hG : HasSquareVariationAlong G brG)
    (hFG : HasQuadraticCovariationAlong F G covFG)
    (T : NNReal) {c : ℝ} (hc : c ≠ 0) :
    eVariationOn covFG (Icc 0 T) ≤
      ENNReal.ofReal ((c ^ 2 * brF T + (c⁻¹) ^ 2 * brG T) / 2) := by
  let plusV : NNReal → ℝ := fun t ↦ c ^ 2 * brF t + 2 * covFG t + (c⁻¹) ^ 2 * brG t
  let minusV : NNReal → ℝ := fun t ↦ c ^ 2 * brF t - 2 * covFG t + (c⁻¹) ^ 2 * brG t
  have hFscaled : HasSquareVariationAlong (c • F) (fun t ↦ c ^ 2 * brF t) :=
    HasSquareVariationAlong.smul hF c
  have hGscaled : HasSquareVariationAlong (c⁻¹ • G) (fun t ↦ (c⁻¹) ^ 2 * brG t) :=
    HasSquareVariationAlong.smul hG c⁻¹
  have hFGscaled : HasQuadraticCovariationAlong (c • F) (c⁻¹ • G) covFG := by
    -- Proof comment: the reciprocal scaling keeps the mixed bracket path unchanged because
    -- `c * c⁻¹ = 1`.
    simpa [mul_inv_cancel₀ hc] using HasQuadraticCovariationAlong.smul hFG c c⁻¹
  have hplus : HasSquareVariationAlong ((c • F) + (c⁻¹ • G)) plusV := by
    -- Proof comment: the rescaled plus-combination has the explicit square-variation witness
    -- predicted by the polarization identity.
    simpa [plusV] using
      (HasSquareVariationAlong.add_of_covariation hFscaled hGscaled hFGscaled)
  have hminus : HasSquareVariationAlong ((c • F) - (c⁻¹ • G)) minusV := by
    -- Proof comment: the rescaled minus-combination has the companion explicit witness.
    simpa [minusV] using
      (HasSquareVariationAlong.sub_of_covariation hFscaled hGscaled hFGscaled)
  obtain ⟨hplus_zero, hplus_mono⟩ := HasSquareVariationAlong.zero_and_monotone hplus
  obtain ⟨hminus_zero, hminus_mono⟩ := HasSquareVariationAlong.zero_and_monotone hminus
  have hquarter :
      ((1 / 4 : ℝ) • (plusV - minusV)) = covFG := by
    -- Proof comment: the quarter-difference of the two explicit witnesses is exactly the
    -- original covariation path.
    funext t
    simp [Pi.smul_apply, Pi.sub_apply, plusV, minusV, smul_eq_mul]
    ring_nf
  have hendpoint :
      (plusV T - plusV 0) + (minusV T - minusV 0) =
        2 * (c ^ 2 * brF T + (c⁻¹) ^ 2 * brG T) := by
    -- Proof comment: the monotone witnesses both start at `0`, so only their terminal values
    -- contribute to the variation bound.
    rw [hplus_zero, hminus_zero]
    simp only [plusV, minusV]
    ring
  calc
    eVariationOn covFG (Icc 0 T)
        = eVariationOn (((1 / 4 : ℝ) • (plusV - minusV))) (Icc 0 T) := by
            rw [hquarter]
    _ ≤ (‖(1 / 4 : ℝ)‖₊ : ℝ≥0∞) * eVariationOn (plusV - minusV) (Icc 0 T) := by
          -- Proof comment: total variation is Lipschitz under multiplication by a constant.
          exact eVariationOn.Icc_const_mul_le (f := plusV - minusV) (a := 1 / 4) (T := T)
    _ ≤ (‖(1 / 4 : ℝ)‖₊ : ℝ≥0∞) *
          ENNReal.ofReal ((plusV T - plusV 0) + (minusV T - minusV 0)) := by
          -- Proof comment: the difference of two monotone witnesses has variation controlled by
          -- the sum of their endpoint increments.
          have hvarBound :
              eVariationOn (plusV - minusV) (Icc 0 T) ≤
                ENNReal.ofReal ((plusV T - plusV 0) + (minusV T - minusV 0)) := by
            simpa using
              (eVariationOn.Icc_sub_le_of_monotone
                (G := plusV - minusV) (Gplus := plusV) (Gminus := minusV)
                rfl hplus_mono hminus_mono (s := 0) (t := T) bot_le)
          have hscaled :
              (‖(1 / 4 : ℝ)‖₊ : ℝ≥0∞) * eVariationOn (plusV - minusV) (Icc 0 T) ≤
                (‖(1 / 4 : ℝ)‖₊ : ℝ≥0∞) *
                  ENNReal.ofReal ((plusV T - plusV 0) + (minusV T - minusV 0)) :=
            mul_le_mul_right hvarBound (‖(1 / 4 : ℝ)‖₊ : ℝ≥0∞)
          simpa [mul_comm] using hscaled
    _ = ENNReal.ofReal ((c ^ 2 * brF T + (c⁻¹) ^ 2 * brG T) / 2) := by
          rw [HasQuadraticCovariationAlong.enorm_one_quarter,
            ← ENNReal.ofReal_mul (show 0 ≤ (1 / 4 : ℝ) by positivity), hendpoint]
          congr 1
          ring

/-- The fourth-root optimizer makes the weighted endpoint average equal
to the geometric mean `Real.sqrt (a * b)` when `a, b > 0`. -/
private lemma HasQuadraticCovariationAlong.weighted_half_eq_sqrt_mul
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    let c : ℝ := Real.sqrt (Real.sqrt (b / a))
    (c ^ 2 * a + (c⁻¹) ^ 2 * b) / 2 = Real.sqrt (a * b) := by
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  let c : ℝ := Real.sqrt (Real.sqrt (b / a))
  have hc_sq : c ^ 2 = Real.sqrt (b / a) := by
    -- Proof comment: squaring the fourth-root optimizer removes one layer of `sqrt`.
    dsimp [c]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have hcinv_sq : (c⁻¹) ^ 2 = Real.sqrt (a / b) := by
    -- Proof comment: the reciprocal square corresponds to swapping the quotient.
    calc
      (c⁻¹) ^ 2 = (c ^ 2)⁻¹ := by rw [inv_pow]
      _ = (Real.sqrt (b / a))⁻¹ := by rw [hc_sq]
      _ = Real.sqrt ((b / a)⁻¹) := by rw [← Real.sqrt_inv]
      _ = Real.sqrt (a / b) := by
          congr 1
          field_simp [ha_pos.ne', hb_pos.ne']
  have htermF : c ^ 2 * a = Real.sqrt (a * b) := by
    -- Proof comment: the optimizer makes the first weighted term equal to the geometric mean.
    let sa : ℝ := Real.sqrt a
    let sb : ℝ := Real.sqrt b
    have hsa_pos : 0 < sa := by
      dsimp [sa]
      exact Real.sqrt_pos.2 ha_pos
    have hsa_ne : sa ≠ 0 := hsa_pos.ne'
    calc
      c ^ 2 * a = (sb / sa) * (sa * sa) := by
        rw [hc_sq, Real.sqrt_div hb a, ← Real.sq_sqrt ha]
        rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
        dsimp [sa, sb]
        rw [pow_two]
      _ = sb * sa := by
          field_simp [hsa_ne]
      _ = Real.sqrt (a * b) := by
          dsimp [sa, sb]
          rw [mul_comm, ← Real.sqrt_mul ha b]
  have htermG : (c⁻¹) ^ 2 * b = Real.sqrt (a * b) := by
    -- Proof comment: the reciprocal weighted term matches the same geometric mean.
    let sa : ℝ := Real.sqrt a
    let sb : ℝ := Real.sqrt b
    have hsb_pos : 0 < sb := by
      dsimp [sb]
      exact Real.sqrt_pos.2 hb_pos
    have hsb_ne : sb ≠ 0 := hsb_pos.ne'
    calc
      (c⁻¹) ^ 2 * b = (sa / sb) * (sb * sb) := by
        rw [hcinv_sq, Real.sqrt_div ha b, ← Real.sq_sqrt hb]
        rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
        dsimp [sa, sb]
        rw [pow_two]
      _ = sa * sb := by
          field_simp [hsb_ne]
      _ = Real.sqrt (a * b) := by
          dsimp [sa, sb]
          rw [← Real.sqrt_mul ha b]
  -- Proof comment: both weighted terms coincide with the same optimal value.
  dsimp [c]
  rw [htermF, htermG]
  ring

/-- If `brAdd` and `brSub` are chosen square-
variation realizations of `F + G` and `F - G`, then `((1 / 4) • (brAdd - brSub))` realizes the
quadratic covariation of `F` and `G`; equivalently,
`⟨F,G⟩_T = (⟨F + G⟩_T - ⟨F - G⟩_T) / 4`. -/
theorem HasQuadraticCovariationAlong.of_square_variation
    {F G : ContinuousMap NNReal ℝ} {brAdd brSub : NNReal → ℝ}
    (hAdd : HasSquareVariationAlong (F + G) brAdd)
    (hSub : HasSquareVariationAlong (F - G) brSub) :
    HasQuadraticCovariationAlong F G ((1 / 4 : ℝ) • (brAdd - brSub)) := by
  intro T
  have hpolarized :
      Tendsto
        (fun n ↦
          ((dyadic_p_variation_sum 2 (F + G) T n) -
            (dyadic_p_variation_sum 2 (F - G) T n)) / 4)
        atTop
        (nhds (((1 / 4 : ℝ) • (brAdd - brSub)) T)) := by
    -- Proof comment: the mixed dyadic sums are the polarized difference of the two square
    -- variation sums, so their limit is the same polarized difference of the witness paths.
    simpa [Pi.smul_apply, Pi.sub_apply, div_eq_mul_inv, smul_eq_mul, mul_assoc, mul_left_comm,
      mul_comm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      ((HasSquareVariationAlongPartition.tendsto_partition_sum hAdd T).sub
        (HasSquareVariationAlongPartition.tendsto_partition_sum hSub T)).mul_const (1 / 4 : ℝ)
  convert hpolarized using 1
  ext n
  exact partitionQuadraticCovariationSum_eq_polarization
    TimePartition.dyadicPartitionSequence F G T n

/-- Given dyadic square-variation witnesses `brF` and `brG` and a dyadic quadratic
covariation witness `covFG`, the extended total variation of `covFG` on `[0, T]` is bounded
by the geometric mean `Real.sqrt (brF T * brG T)`. -/
theorem HasQuadraticCovariationAlong.eVariationOn_le_sqrt_mul
    {F G : ContinuousMap NNReal ℝ} {brF brG covFG : NNReal → ℝ}
    (hF : HasSquareVariationAlong F brF)
    (hG : HasSquareVariationAlong G brG)
    (hFG : HasQuadraticCovariationAlong F G covFG)
    (T : NNReal) :
    eVariationOn covFG (Icc 0 T) ≤ ENNReal.ofReal (Real.sqrt (brF T * brG T)) := by
  obtain ⟨hbrF_zero, hbrF_mono⟩ := HasSquareVariationAlong.zero_and_monotone hF
  obtain ⟨hbrG_zero, hbrG_mono⟩ := HasSquareVariationAlong.zero_and_monotone hG
  have hbrF_nonneg : 0 ≤ brF T := by
    simpa [hbrF_zero] using hbrF_mono (show (0 : NNReal) ≤ T by exact bot_le)
  have hbrG_nonneg : 0 ≤ brG T := by
    simpa [hbrG_zero] using hbrG_mono (show (0 : NNReal) ≤ T by exact bot_le)
  have hinv_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) := by
    simpa only [Function.comp_def, one_mul] using
      (tendsto_mul_add_inv_atTop_nhds_zero 1 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hsq_nat : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2) atTop (nhds 0) := by
    -- Proof comment: the reciprocal square still tends to `0`.
    simpa using hinv_nat.pow 2
  by_cases hbrF_T_zero : brF T = 0
  · have hbound :
        ∀ n : ℕ,
          eVariationOn covFG (Icc 0 T) ≤
            ENNReal.ofReal ((((n : ℝ) + 1)⁻¹) ^ 2 * brG T / 2) := by
      intro n
      -- Proof comment: if `brF T = 0`, the weighted estimate with `c = n + 1` leaves only the
      -- vanishing reciprocal-square term.
      simpa [hbrF_T_zero] using
        (HasQuadraticCovariationAlong.eVariationOn_le_weighted_sum
          hF hG hFG T (c := (n : ℝ) + 1) (by positivity))
    have hbound_tendsto_real :
        Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2 * brG T / 2) atTop (nhds 0) := by
      -- Proof comment: the remaining real bound is a fixed multiple of a reciprocal square.
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (hsq_nat.const_mul (brG T / 2))
    have hbound_tendsto :
        Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((((n : ℝ) + 1)⁻¹) ^ 2 * brG T / 2))
          atTop
          (nhds 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hbound_tendsto_real
    have hle_zero : eVariationOn covFG (Icc 0 T) ≤ 0 := by
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds hbound_tendsto hbound
    simpa [hbrF_T_zero] using hle_zero
  · by_cases hbrG_T_zero : brG T = 0
    · have hbound :
          ∀ n : ℕ,
            eVariationOn covFG (Icc 0 T) ≤
              ENNReal.ofReal ((((n : ℝ) + 1)⁻¹) ^ 2 * brF T / 2) := by
        intro n
        -- Proof comment: if `brG T = 0`, use the weighted estimate with `c = (n + 1)⁻¹`.
        simpa [hbrG_T_zero, pow_two, inv_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
          using
            (HasQuadraticCovariationAlong.eVariationOn_le_weighted_sum
              hF hG hFG T (c := ((n : ℝ) + 1)⁻¹) (by positivity))
      have hbound_tendsto_real :
          Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) ^ 2 * brF T / 2) atTop (nhds 0) := by
        -- Proof comment: again the weighted endpoint bound decays like a reciprocal square.
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
          (hsq_nat.const_mul (brF T / 2))
      have hbound_tendsto :
          Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((((n : ℝ) + 1)⁻¹) ^ 2 * brF T / 2))
            atTop
            (nhds 0) := by
        simpa only [Function.comp_def, ENNReal.ofReal_zero] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hbound_tendsto_real
      have hle_zero : eVariationOn covFG (Icc 0 T) ≤ 0 := by
        exact le_of_tendsto_of_tendsto' tendsto_const_nhds hbound_tendsto hbound
      simpa [hbrG_T_zero] using hle_zero
    · have hbrF_pos : 0 < brF T := lt_of_le_of_ne hbrF_nonneg (Ne.symm hbrF_T_zero)
      have hbrG_pos : 0 < brG T := lt_of_le_of_ne hbrG_nonneg (Ne.symm hbrG_T_zero)
      let c : ℝ := Real.sqrt (Real.sqrt (brG T / brF T))
      have hc : c ≠ 0 := by
        -- Proof comment: in the strictly positive case, the fourth-root optimizer is nonzero.
        dsimp [c]
        exact Real.sqrt_ne_zero'.2 (Real.sqrt_pos.2 (div_pos hbrG_pos hbrF_pos))
      have hweighted :=
        HasQuadraticCovariationAlong.eVariationOn_le_weighted_sum
          hF hG hFG T (c := c) hc
      have hopt :
          (c ^ 2 * brF T + (c⁻¹) ^ 2 * brG T) / 2 =
            Real.sqrt (brF T * brG T) := by
        -- Proof comment: the fourth-root choice of `c` realizes the weighted bound exactly at
        -- the geometric mean.
        simpa [c] using
          (HasQuadraticCovariationAlong.weighted_half_eq_sqrt_mul hbrF_nonneg hbrG_nonneg hbrF_T_zero hbrG_T_zero)
      rw [hopt] at hweighted
      exact hweighted

end

/-- Continuous square-variation witnesses for `F - G` and `F + G`
produce a continuous quadratic-covariation witness for `F` and `G`. -/
lemma HasQuadraticCovariationAlongPartition.of_square_witnesses
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P]
    {F G Vsub Vadd : ContinuousMap NNReal ℝ}
    (hVsub : HasSquareVariationAlongPartition (F - G) P Vsub)
    (hVadd : HasSquareVariationAlongPartition (F + G) P Vadd) :
    HasQuadraticCovariationAlongPartition F G P
      (((1 / 4 : ℝ) • (Vadd - Vsub)) : ContinuousMap NNReal ℝ) := by
  intro T
  -- Pass to the limit in the polarized difference of the two square-variation sums.
  have hpolarized :
      Tendsto
        (fun n ↦
          ((partitionPVariationSum P 2 (F + G) T n) -
            (partitionPVariationSum P 2 (F - G) T n)) / 4)
        atTop
        (nhds ((((1 / 4 : ℝ) • (Vadd - Vsub)) : ContinuousMap NNReal ℝ) T)) := by
    simpa [ContinuousMap.smul_apply, ContinuousMap.sub_apply, div_eq_mul_inv, smul_eq_mul,
      mul_comm, mul_left_comm, mul_assoc] using
      ((HasSquareVariationAlongPartition.tendsto_partition_sum hVadd T).sub
        (HasSquareVariationAlongPartition.tendsto_partition_sum hVsub T)).mul_const
        ((1 / 4 : ℝ))
  -- Replace the source sequence by the partition-sum polarization formula.
  convert hpolarized using 1
  ext n
  exact partitionQuadraticCovariationSum_eq_polarization P F G T n

-- Proof sketch: choose continuous square-variation realizations of `F + G` and `F - G`, define
-- the mixed bracket by the polarization formula
-- `((⟨F + G⟩ - ⟨F - G⟩) / 4)_T`, and pass to the limit in the partition sums using the
-- termwise polarization identity for mixed increments.
/-- If `F + G` and `F - G` have continuous square variation along the admissible partition
sequence `P`, then the quadratic covariation `⟨F,G⟩` along `P` exists and is represented by a
continuous path. -/
theorem HasContinuousSquareVariationAlongPartition.exists_covariation
    (P : ℕ → ℕ → NNReal) [IsAdmissiblePartitionSequence P] {F G : ContinuousMap NNReal ℝ}
    (hFsubG : HasContinuousSquareVariationAlongPartition (F - G) P)
    (hFaddG : HasContinuousSquareVariationAlongPartition (F + G) P) :
    ∃ covFG : ContinuousMap NNReal ℝ, HasQuadraticCovariationAlongPartition F G P covFG := by
  rcases hFsubG with ⟨Vsub, hVsub⟩
  rcases hFaddG with ⟨Vadd, hVadd⟩
  -- Use the polarized difference of the two square-variation witnesses as the bracket path.
  refine ⟨((1 / 4 : ℝ) • (Vadd - Vsub)), ?_⟩
  exact HasQuadraticCovariationAlongPartition.of_square_witnesses P hVsub hVadd

/-- If `F + G` and `F - G` lie in `𝒞_qv`, then the dyadic quadratic covariation `⟨F,G⟩` exists and
is represented by a continuous path. -/
theorem exists_quadratic_covariation_along_of_hasContinuousSquareVariation
    {F G : ContinuousMap NNReal ℝ}
    (hFsubG : HasContinuousSquareVariation (F - G))
    (hFaddG : HasContinuousSquareVariation (F + G)) :
    ∃ covFG : ContinuousMap NNReal ℝ, HasQuadraticCovariationAlong F G covFG := by
  -- Unfold the dyadic abbreviations once and reuse the partition-level existence result.
  simpa [HasContinuousSquareVariation, HasQuadraticCovariationAlong] using
    HasContinuousSquareVariationAlongPartition.exists_covariation
      TimePartition.dyadicPartitionSequence hFsubG hFaddG

namespace eVariationOn

open TimePartition
open scoped BigOperators

/-- Pairing the even and odd summands of a sequence recovers the sum
over the doubled initial range. -/
private lemma sum_pairs_eq_sum_range_double (f : ℕ → ℝ≥0∞) :
    ∀ m : ℕ, Finset.sum (Finset.range m) (fun k ↦ f (2 * k) + f (2 * k + 1)) =
      Finset.sum (Finset.range (2 * m)) f
  | 0 => by
      simp
  | m + 1 => by
      -- Proof comment: append the new even/odd pair and split the doubled range at its last two
      -- indices.
      rw [Finset.sum_range_succ, sum_pairs_eq_sum_range_double f m]
      have hsplit : 2 * (m + 1) = 2 * m + 1 + 1 := by
        ring
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ]
      ring

/-- A sum over a longer initial range agrees with the shorter one when
all tail terms vanish. -/
private lemma sum_range_eq_of_tail_zero (f : ℕ → ℝ≥0∞) {m n : ℕ} (hmn : m ≤ n)
    (hzero : ∀ k, m ≤ k → f k = 0) :
    Finset.sum (Finset.range n) f = Finset.sum (Finset.range m) f := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Finset.sum_range_add]
  have htail : Finset.sum (Finset.range l) (fun x ↦ f (m + x)) = 0 := by
    -- Proof comment: after the truncation index both clipped dyadic endpoints equal `T`, so the
    -- remaining increments vanish.
    refine Finset.sum_eq_zero ?_
    intro x hx
    exact hzero (m + x) (Nat.le_add_right m x)
  rw [htail, add_zero]

/-- A coarse clipped dyadic increment is bounded by the sum of the two
corresponding refined increments. -/
private lemma coarseDyadicIncrement_le_refinedPair
    (G : ContinuousMap NNReal ℝ) (T : NNReal) (n k : ℕ) :
    ENNReal.ofReal
        |G (clippedDyadicPoint T n (k + 1)) - G (clippedDyadicPoint T n k)| ≤
      ENNReal.ofReal
          |G (clippedDyadicPoint T (n + 1) (2 * k + 1)) -
            G (clippedDyadicPoint T (n + 1) (2 * k))| +
        ENNReal.ofReal
          |G (clippedDyadicPoint T (n + 1) (2 * k + 2)) -
            G (clippedDyadicPoint T (n + 1) (2 * k + 1))| := by
  -- Proof comment: identify the coarse endpoints with the even refined endpoints and then apply
  -- the triangle inequality with the odd refined midpoint.
  have hleft :
      clippedDyadicPoint T n k = clippedDyadicPoint T (n + 1) (2 * k) :=
    clippedDyadicPoint_refine_even T n k
  have hright :
      clippedDyadicPoint T n (k + 1) = clippedDyadicPoint T (n + 1) (2 * k + 2) := by
    simpa [two_mul, add_assoc, add_left_comm, add_comm] using
      clippedDyadicPoint_refine_even T n (k + 1)
  simp_rw [← Real.dist_eq, ← edist_dist]
  rw [hleft, hright]
  simpa [two_mul, add_assoc, add_left_comm, add_comm] using
    edist_triangle (G (clippedDyadicPoint T (n + 1) (2 * k + 2)))
      (G (clippedDyadicPoint T (n + 1) (2 * k + 1)))
      (G (clippedDyadicPoint T (n + 1) (2 * k)))

/-- The dyadic first-variation approximation on `[0, T]`, obtained by summing the absolute
increments of `G` along the truncated dyadic mesh of order `n`. -/
def dyadicSumUpTo (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) : ℝ≥0∞ :=
  Finset.sum (Finset.range (dyadicCeilIndex n T)) fun k ↦
    ENNReal.ofReal |G (clippedDyadicPoint T n (k + 1)) - G (clippedDyadicPoint T n k)|

/-- Every clipped dyadic first-variation sum is bounded above by the
total variation on `Set.Icc 0 T`. -/
lemma dyadicSumUpTo_le
    (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) :
    dyadicSumUpTo G T n ≤ eVariationOn G (Set.Icc 0 T) := by
  let point : ℕ → NNReal := clippedDyadicPoint T n
  let m : ℕ := dyadicCeilIndex n T
  have hpoint_mono : Monotone point := clippedDyadicPoint_monotone T n
  have hpoint_mem : ∀ i, point i ∈ Set.Icc 0 T := fun i ↦ clippedDyadicPoint_mem_Icc T n i
  -- Proof comment: the clipped dyadic row is an admissible monotone parameterization of points in
  -- `Set.Icc 0 T`, so its increment sum is controlled by `eVariationOn.sum_le`.
  simpa only [dyadicSumUpTo, point, m, edist_dist, Real.dist_eq] using
    (eVariationOn.sum_le (f := G) (s := Set.Icc 0 T) (n := m) (u := point) hpoint_mono hpoint_mem)

-- Proof sketch: each interval of the order-`n` truncated dyadic partition is split into two
-- consecutive subintervals at level `n + 1`; apply the triangle inequality to the corresponding
-- increment of `G` and sum over all coarse intervals.
/-- Refining the truncated dyadic partition can only increase the first-variation sum. -/
theorem dyadicSumUpTo_monotone (G : ContinuousMap NNReal ℝ) (T : NNReal) :
    Monotone (dyadicSumUpTo G T) := by
  refine monotone_nat_of_le_succ ?_
  intro n
  let coarseBound : ℕ := dyadicCeilIndex n T
  let refinedBound : ℕ := dyadicCeilIndex (n + 1) T
  let refinedTerm : ℕ → ℝ≥0∞ := fun j ↦
    ENNReal.ofReal
      |G (clippedDyadicPoint T (n + 1) (j + 1)) - G (clippedDyadicPoint T (n + 1) j)|
  have hpointwise :
      ∀ k ∈ Finset.range coarseBound,
        ENNReal.ofReal
            |G (clippedDyadicPoint T n (k + 1)) - G (clippedDyadicPoint T n k)| ≤
          refinedTerm (2 * k) + refinedTerm (2 * k + 1) := by
    intro k hk
    simpa [refinedTerm] using coarseDyadicIncrement_le_refinedPair G T n k
  have htail_zero :
      ∀ j, refinedBound ≤ j → refinedTerm j = 0 := by
    intro j hj
    have hj_succ : refinedBound ≤ j + 1 := le_trans hj (Nat.le_succ _)
    simp [refinedTerm, clippedDyadicPoint_eq_time_of_le_ceil T (n + 1) j hj,
      clippedDyadicPoint_eq_time_of_le_ceil T (n + 1) (j + 1) hj_succ]
  have hbound :
      refinedBound ≤ 2 * coarseBound := dyadicCeilIndex_succ_le_double T n
  -- Proof comment: compare each coarse increment with the corresponding refined pair, then note
  -- that every refined term after the truncation index vanishes because the clipped dyadic row has
  -- already reached the terminal time `T`.
  unfold dyadicSumUpTo
  calc
    Finset.sum (Finset.range coarseBound) (fun k ↦
        ENNReal.ofReal
          |G (clippedDyadicPoint T n (k + 1)) - G (clippedDyadicPoint T n k)|)
        ≤ Finset.sum (Finset.range coarseBound) fun k ↦
            refinedTerm (2 * k) + refinedTerm (2 * k + 1) := by
          refine Finset.sum_le_sum hpointwise
    _ = Finset.sum (Finset.range (2 * coarseBound)) refinedTerm := by
      simpa using sum_pairs_eq_sum_range_double refinedTerm coarseBound
    _ = Finset.sum (Finset.range refinedBound) refinedTerm := by
      exact sum_range_eq_of_tail_zero refinedTerm hbound htail_zero

/-- Summing consecutive interval sums along a monotone discrete chain
collapses to the single sum over the full interval between its endpoints. -/
private lemma sumIntervals_eq_sum_Ico (f : ℕ → ℝ≥0∞) {u : ℕ → ℕ} (hu : Monotone u) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (u i) (u (i + 1)), f j) =
      ∑ j ∈ Finset.Ico (u 0) (u n), f j := by
  -- Proof comment: consecutive `Ico` blocks along a monotone index chain glue together without
  -- overlap.
  induction n with
  | zero => simp
  | succ n ih =>
    have hu0n : u 0 ≤ u n := hu (Nat.zero_le _)
    have hun : u n ≤ u (n + 1) := hu (Nat.le_succ _)
    rw [Finset.sum_range_succ, ih, ← Finset.sum_union]
    · simp [Finset.Ico_union_Ico_eq_Ico hu0n hun]
    · exact Finset.Ico_disjoint_Ico_consecutive _ _ _

/-- A monotone discrete subchain of a finite chain has no more total
increment than the full chain. -/
private lemma selectedChain_le_fullChain (F : ℕ → ℝ) {u : ℕ → ℕ} (hu : Monotone u) {n m : ℕ}
    (hum : ∀ i ≤ n, u i ≤ m) :
    ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i)) ≤
      ∑ j ∈ Finset.range m, edist (F (j + 1)) (F j) := by
  -- Proof comment: each selected jump is dominated by the adjacent increments over its index
  -- interval, and the union of those intervals stays inside the full chain up to `m`.
  calc
    ∑ i ∈ Finset.range n, edist (F (u (i + 1))) (F (u i))
      ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico (u i) (u (i + 1)), edist (F (j + 1)) (F j) := by
          refine Finset.sum_le_sum ?_
          intro i hi
          rw [edist_comm (F (u (i + 1))) (F (u i))]
          simpa only [edist_comm (F _) (F (_ + 1))] using
            edist_le_Ico_sum_edist F (hu (Nat.le_succ i))
    _ = ∑ j ∈ Finset.Ico (u 0) (u n), edist (F (j + 1)) (F j) := by
          simpa using sumIntervals_eq_sum_Ico (fun j ↦ edist (F (j + 1)) (F j)) hu n
    _ ≤ ∑ j ∈ Finset.range m, edist (F (j + 1)) (F j) := by
          exact Finset.sum_mono_set (f := fun j ↦ edist (F (j + 1)) (F j)) <| by
            intro j hj
            rw [Finset.mem_Ico] at hj
            rw [Finset.mem_range]
            exact lt_of_lt_of_le hj.2 (hum n le_rfl)

/-- Any monotone subchain of the clipped dyadic row contributes no more
variation than the full consecutive dyadic row up to the truncation index. -/
private lemma selectedChain_le_fullDyadicChain
    (G : ContinuousMap NNReal ℝ) (T : NNReal) (n : ℕ) {u : ℕ → ℕ} (hu : Monotone u) {k : ℕ}
    (hum : ∀ i ≤ k, u i ≤ dyadicCeilIndex n T) :
    ∑ i ∈ Finset.range k,
        edist (G (clippedDyadicPoint T n (u (i + 1)))) (G (clippedDyadicPoint T n (u i))) ≤
      dyadicSumUpTo G T n := by
  -- Proof comment: each selected jump is bounded by the adjacent dyadic increments across the
  -- corresponding index interval, and those index intervals merge into one subset of the active
  -- dyadic range.
  let F : ℕ → ℝ := fun j ↦ G (clippedDyadicPoint T n j)
  calc
    ∑ i ∈ Finset.range k, edist (G (clippedDyadicPoint T n (u (i + 1))))
        (G (clippedDyadicPoint T n (u i)))
      = ∑ i ∈ Finset.range k, edist (F (u (i + 1))) (F (u i)) := by
          rfl
    _ ≤ ∑ j ∈ Finset.range (dyadicCeilIndex n T), edist (F (j + 1)) (F j) := by
          refine selectedChain_le_fullChain F hu ?_
          intro i hi
          exact hum i hi
    _ = dyadicSumUpTo G T n := by
          unfold dyadicSumUpTo
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp only [F, edist_dist, Real.dist_eq]

-- Proof sketch: the preceding monotonicity gives existence of the limit in `ℝ≥0∞`, and the
-- characterization of total variation as the supremum over partition sums identifies that limit
-- with the extended total variation on `Set.Icc 0 T`.
/-- For a continuous real-valued path `G`, the first-variation sums along the dyadic partitions
clipped at `T` converge to the extended total variation of `G` on `Set.Icc 0 T`. -/
theorem tendsto_dyadicSumUpTo (G : ContinuousMap NNReal ℝ) (T : NNReal) :
    Tendsto (fun n ↦ dyadicSumUpTo G T n) atTop (nhds (eVariationOn G (Set.Icc 0 T))) := by
  have hmono : Monotone (dyadicSumUpTo G T) := dyadicSumUpTo_monotone G T
  have hupper :
      ∀ n, dyadicSumUpTo G T n ≤ eVariationOn G (Set.Icc 0 T) :=
    dyadicSumUpTo_le G T
  have htendstoSup :
      Tendsto (fun n ↦ dyadicSumUpTo G T n) atTop
        (nhds (⨆ n, dyadicSumUpTo G T n)) :=
    tendsto_atTop_iSup hmono
  have hSup_le :
      (⨆ n, dyadicSumUpTo G T n) ≤ eVariationOn G (Set.Icc 0 T) := by
    exact iSup_le hupper
  have hle_iSup :
      eVariationOn G (Set.Icc 0 T) ≤ ⨆ n, dyadicSumUpTo G T n := by
    -- Round a fixed finite variation witness up to the dyadic mesh and compare the resulting
    -- discrete chain with the full dyadic row.
    refine le_of_forall_lt ?_
    intro v hv
    unfold eVariationOn at hv
    obtain ⟨⟨k, u, hu_mono, hu_mem⟩, huv⟩ := lt_iSup_iff.mp hv
    let approxIndex : ℕ → ℕ → ℕ := fun n i ↦ dyadicCeilIndex n (u i)
    let approxPoint : ℕ → ℕ → NNReal := fun n i ↦ clippedDyadicCeilPoint T n (u i)
    let approxSum : ℕ → ℝ≥0∞ := fun n ↦
      ∑ i ∈ Finset.range k, edist (G (approxPoint n (i + 1))) (G (approxPoint n i))
    have happrox :
        Tendsto approxSum atTop
          (nhds (∑ i ∈ Finset.range k, edist (G (u (i + 1))) (G (u i)))) := by
      -- Proof comment: each rounded-up witness point converges back to the original witness point,
      -- so the corresponding finite sum of metric increments converges to the witness sum.
      refine tendsto_finsetSum _ ?_
      intro i hi
      have hleft :
          Tendsto (fun n ↦ G (approxPoint n (i + 1))) atTop (nhds (G (u (i + 1)))) := by
        exact (G.continuous.continuousAt).tendsto.comp
          (tendsto_clippedDyadicCeilPoint T (hu_mem (i + 1)))
      have hright :
          Tendsto (fun n ↦ G (approxPoint n i)) atTop (nhds (G (u i))) := by
        exact (G.continuous.continuousAt).tendsto.comp
          (tendsto_clippedDyadicCeilPoint T (hu_mem i))
      exact Tendsto.edist hleft hright
    have hv_eventually : ∀ᶠ n in atTop, v < approxSum n := happrox.eventually_const_lt huv
    have hchain :
        ∀ n, approxSum n ≤ dyadicSumUpTo G T n := by
      intro n
      have happrox_mono : Monotone (approxIndex n) :=
        (dyadicCeilIndex_monotone n).comp hu_mono
      have happrox_bound :
          ∀ i ≤ k, approxIndex n i ≤ dyadicCeilIndex n T := by
        intro i hi
        exact dyadicCeilIndex_le_of_mem_Icc T n (hu_mem i)
      -- Proof comment: the rounded witness indices form a monotone dyadic subchain inside the
      -- active clipped row, so their variation is controlled by the full dyadic chain.
      simpa only [approxSum, approxIndex, approxPoint, clippedDyadicCeilPoint] using
        selectedChain_le_fullDyadicChain G T n happrox_mono happrox_bound
    rcases Filter.eventually_atTop.1 (hv_eventually.mono fun n hn ↦ hn.trans_le (hchain n)) with
      ⟨N, hN⟩
    exact lt_iSup_iff.mpr ⟨N, hN N le_rfl⟩
  have hEq :
      (⨆ n, dyadicSumUpTo G T n) = eVariationOn G (Set.Icc 0 T) :=
    le_antisymm hSup_le hle_iSup
  -- Proof comment: the monotone dyadic sums converge to their supremum, and the two-sided order
  -- comparison identifies that supremum with the total variation on `Set.Icc 0 T`.
  simpa [hEq] using htendstoSup

end eVariationOn
