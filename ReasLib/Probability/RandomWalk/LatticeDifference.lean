/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Period.Irreducible
public import ReasLib.Probability.Process.Markov.IrreducibleRecurrence
public import ReasLib.Probability.RandomWalk.Lattice
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Irreducibility and recurrence of lattice difference walks

The difference walk has increments given by subtracting independent steps of the
base walk. If the base lattice walk is translation invariant, irreducible, and
aperiodic, every displacement can reach zero in the difference walk. Translation
invariance then gives irreducibility.

If the base walk is also recurrent, the difference walk is recurrent. Its
probability of being at zero after `n` steps from zero is the sum of the squares of
the base walk's `n`-step point probabilities. For a recurrent difference walk,
positive-time reachability of zero gives almost sure hitting of zero from every
displacement.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 18.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

universe u v

variable {Ω : Type u} {Ω' : Type v} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A translation-invariant lattice kernel is irreducible once every
displacement can reach `0` with positive probability in finitely many steps. -/
lemma translationInvariant_isIrreducible_of_reachesZero
    {d : ℕ} (q : LatticePoint d → LatticePoint d → ENNReal)
    (htranslation : IsTranslationInvariantStepMatrix q)
    [hMarkov : IsMarkovKernel (discreteMatrixKernel q)]
    (hzero :
      ∀ z : LatticePoint d,
        ∃ n : ℕ, 0 < n ∧ 0 < (discreteMatrixKernel q ^ n) z ({0} : Set (LatticePoint d))) :
    Kernel.IsIrreducible
      (Measure.count : Measure (LatticePoint d)) (discreteMatrixKernel q) := by
  let ν : Measure (LatticePoint d) := ((discreteMatrixKernel q 0).toPMF.toMeasure)
  have hkernel :
      discreteMatrixKernel q = Kernel.translate ν := by
    -- Proof comment: a translation-invariant discrete kernel is determined by its origin row.
    symm
    simpa [ν] using
      translationInvariantDiscreteKernel_eq_translate
        (p := q) htranslation
  refine ⟨?_⟩
  intro A hA hApos x
  rcases MeasureTheory.nonempty_of_measure_ne_zero
      (μ := (Measure.count : Measure (LatticePoint d))) (ne_of_gt hApos) with ⟨y, hyA⟩
  rcases hzero (x - y) with ⟨n, hnpos, hreach⟩
  have hxy :
      ((Kernel.translate ν ^ n) x) ({y} : Set (LatticePoint d)) =
        ((Kernel.translate ν ^ n) (x - y)) ({0} : Set (LatticePoint d)) := by
    -- Proof comment: both singleton masses are the same translated origin mass.
    calc
      ((Kernel.translate ν ^ n) x) ({y} : Set (LatticePoint d)) =
          ((Kernel.translate ν ^ n) (0 : LatticePoint d)) ({y - x} : Set (LatticePoint d)) := by
            simpa using
              Kernel.translate_pow_apply_singleton
                (μ := ν) n x y
      _ =
          ((Kernel.translate ν ^ n) (x - y)) ({0} : Set (LatticePoint d)) := by
            symm
            simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using
              Kernel.translate_pow_apply_singleton
                (μ := ν) n (x - y) (0 : LatticePoint d)
  have hreach' :
      0 < ((Kernel.translate ν ^ n) (x - y)) ({0} : Set (LatticePoint d)) := by
    simpa [hkernel] using hreach
  have hy_singleton_pos :
      0 < ((discreteMatrixKernel q ^ n) x) ({y} : Set (LatticePoint d)) := by
    have hy_singleton_pos' :
        0 < ((Kernel.translate ν ^ n) x) ({y} : Set (LatticePoint d)) := by
      rw [hxy]
      exact hreach'
    simpa [hkernel] using hy_singleton_pos'
  refine ⟨n, lt_of_lt_of_le hy_singleton_pos ?_⟩
  exact measure_mono (show ({y} : Set (LatticePoint d)) ⊆ A from Set.singleton_subset_iff.2 hyA)

/-- For a translation-invariant, aperiodic lattice walk irreducible with respect to counting
measure, the free difference walk has positive mass of reaching zero at some strictly positive
time from every displacement. -/
lemma differenceStepMatrix_reachesZero
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    [hMarkov : IsMarkovKernel (discreteMatrixKernel p)]
    [Kernel.IsIrreducible (Measure.count : Measure (LatticePoint d)) (discreteMatrixKernel p)]
    (htranslation : IsTranslationInvariantStepMatrix p)
    (haperiodic : IsAperiodic (discreteMatrixKernel p)) :
    ∀ z : LatticePoint d,
      ∃ n : ℕ, 0 < n ∧ 0 < (discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^ n) z
        ({0} : Set (LatticePoint d)) := by
  intro z
  let ν0 : PMF (LatticePoint d) := (discreteMatrixKernel p 0).toPMF
  let μn : ℕ → Measure (LatticePoint d) :=
    fun n ↦ ((discreteMatrixKernel p ^ n) (0 : LatticePoint d))
  rcases eventually_pos_transition_of_aperiodic (discreteMatrixKernel p) haperiodic 0 (0 : LatticePoint d) with
    ⟨N0, hN0⟩
  rcases eventually_pos_transition_of_aperiodic (discreteMatrixKernel p) haperiodic 0 z with ⟨Nz, hNz⟩
  let n : ℕ := max N0 Nz + 1
  have hn_pos : 0 < n := by
    exact Nat.succ_pos _
  have hn_ge_zero : N0 ≤ n := by
    exact le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
  have hn_ge_z : Nz ≤ n := by
    exact le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
  have hmass_zero :
      0 < μn n ({0} : Set (LatticePoint d)) := by
    exact hN0 n hn_ge_zero
  have hmass_z :
      0 < μn n ({z} : Set (LatticePoint d)) := by
    exact hNz n hn_ge_z
  have hμn :
      ((Kernel.translate ν0.toMeasure ^ n) (0 : LatticePoint d)) = μn n := by
    -- Proof comment: the base kernel agrees with the convolution kernel driven by the origin row,
    -- so their `n`-step origin laws coincide.
    simpa [ν0, μn] using
      congrArg
        (fun κ : Kernel (LatticePoint d) (LatticePoint d) ↦
          (κ ^ n) (0 : LatticePoint d))
        (translationInvariantDiscreteKernel_eq_translate
          (p := p) htranslation)
  have htranslate :
      ((discreteMatrixKernel (differenceStepMatrix ν0) ^ n) z) ({0} : Set (LatticePoint d)) =
        ((discreteMatrixKernel (differenceStepMatrix ν0) ^ n) (0 : LatticePoint d))
          ({-z} : Set (LatticePoint d)) := by
    -- Proof comment: translation invariance of the difference walk lets us move the target `0`
    -- back to the origin row and record only the displacement `-z`.
    rw [differenceStepMatrix, latticeConvolutionStepMatrixKernel_eq]
    simpa using
      Kernel.translate_pow_apply_singleton
        (μ := (differenceStepPMF ν0).toMeasure) n z (0 : LatticePoint d)
  have hconv :
      (μn n ∗ (μn n).map (fun x : LatticePoint d ↦ -x)) ({-z} : Set (LatticePoint d)) =
        ∑' w : LatticePoint d,
          Kernel.translate ((μn n).map (fun x : LatticePoint d ↦ -x)) w
              ({-z} : Set (LatticePoint d)) *
            μn n ({w} : Set (LatticePoint d)) := by
    -- Proof comment: evaluate the convolution at `{-z}` and expand the kernel integral into the
    -- singleton-mass series over the lattice.
    rw [← Kernel.translate_comp_measure
      (μ := μn n) (ν := (μn n).map (fun x : LatticePoint d ↦ -x))]
    rw [Measure.bind_apply (measurableSet_singleton (-z)) (Kernel.aemeasurable _)]
    simpa [mul_comm] using
      (MeasureTheory.lintegral_countable'
        (μ := μn n)
        (f := fun w : LatticePoint d ↦
          Kernel.translate ((μn n).map (fun x : LatticePoint d ↦ -x)) w
            ({-z} : Set (LatticePoint d))))
  have hreflect_zero :
      Kernel.translate ((μn n).map (fun x : LatticePoint d ↦ -x))
          (0 : LatticePoint d) ({-z} : Set (LatticePoint d)) =
        μn n ({z} : Set (LatticePoint d)) := by
    -- Proof comment: at the origin, the reflected law assigns mass to `{-z}` exactly when the
    -- original law assigns mass to `{z}`.
    rw [Kernel.translate_apply, Measure.dirac_conv]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (-z))]
    have hpreimage_add :
        (fun x : LatticePoint d ↦ (0 : LatticePoint d) + x) ⁻¹' ({-z} : Set (LatticePoint d)) =
          ({-z} : Set (LatticePoint d)) := by
      ext x
      simp
    rw [hpreimage_add]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (-z))]
    have hpreimage_neg :
        (fun x : LatticePoint d ↦ -x) ⁻¹' ({-z} : Set (LatticePoint d)) =
          ({z} : Set (LatticePoint d)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact neg_injective hx
      · intro hx
        simpa [hx]
    simpa [hpreimage_neg]
  have hterm_pos :
      0 <
        Kernel.translate ((μn n).map (fun x : LatticePoint d ↦ -x))
            (0 : LatticePoint d) ({-z} : Set (LatticePoint d)) *
          μn n ({0} : Set (LatticePoint d)) := by
    rw [hreflect_zero]
    exact ENNReal.mul_pos hmass_z.ne' hmass_zero.ne'
  have hterm_le :
      Kernel.translate ((μn n).map (fun x : LatticePoint d ↦ -x))
          (0 : LatticePoint d) ({-z} : Set (LatticePoint d)) *
        μn n ({0} : Set (LatticePoint d)) ≤
      ∑' w : LatticePoint d,
        Kernel.translate ((μn n).map (fun x : LatticePoint d ↦ -x)) w
            ({-z} : Set (LatticePoint d)) *
          μn n ({w} : Set (LatticePoint d)) := by
    exact ENNReal.le_tsum (f := fun w : LatticePoint d ↦
      Kernel.translate ((μn n).map (fun x : LatticePoint d ↦ -x)) w
        ({-z} : Set (LatticePoint d)) * μn n ({w} : Set (LatticePoint d))) 0
  refine ⟨n, hn_pos, ?_⟩
  -- Proof comment: the positive `w = 0` summand survives in the convolution formula for the
  -- `{-z}` origin mass of the difference walk.
  rw [htranslate, differenceStepMatrix, latticeConvolutionStepMatrixKernel_eq]
  rw [differenceKernelPow_origin_eq_conv_originLaw (ν := ν0) n, hμn, hconv]
  exact lt_of_lt_of_le hterm_pos hterm_le

/-- The free difference walk of a translation-invariant, aperiodic lattice walk
that is irreducible with respect to counting measure is also irreducible with respect to counting measure. -/
lemma differenceStepMatrix_isIrreducible_of_aperiodic
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    [IsMarkovKernel (discreteMatrixKernel p)]
    [Kernel.IsIrreducible (Measure.count : Measure (LatticePoint d)) (discreteMatrixKernel p)]
    (htranslation : IsTranslationInvariantStepMatrix p)
    (haperiodic : IsAperiodic (discreteMatrixKernel p)) :
    Kernel.IsIrreducible
      (Measure.count : Measure (LatticePoint d))
      (discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF))) := by
  let ν : PMF (LatticePoint d) := (discreteMatrixKernel p 0).toPMF
  have hMarkov : IsMarkovKernel (discreteMatrixKernel (differenceStepMatrix ν)) :=
    discreteMatrixKernel_isMarkovKernel _
      (latticeConvolutionStepMatrix_isStochastic (differenceStepPMF ν))
  -- Proof comment: the difference walk is translation invariant, and the positive-hit-to-zero
  -- lemma upgrades that communication property to irreducibility.
  exact
    translationInvariant_isIrreducible_of_reachesZero
      (q := differenceStepMatrix ν) (hMarkov := hMarkov)
      (latticeConvolutionStepMatrix_isTranslationInvariant (differenceStepPMF ν))
      (differenceStepMatrix_reachesZero (p := p) htranslation haperiodic)

/-- The free-difference return mass at the origin is the square-sum
of the base `n`-step origin-row singleton masses. -/
private lemma differenceReturnMass_toReal_eq_squareSum
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    (htranslation : IsTranslationInvariantStepMatrix p)
    [IsMarkovKernel (discreteMatrixKernel p)]
    (n : ℕ) :
    (((discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^ n)
      (0 : LatticePoint d) ({0} : Set (LatticePoint d))).toReal) =
      ∑' z : LatticePoint d,
        ((((discreteMatrixKernel p ^ n) (0 : LatticePoint d) ({z} : Set (LatticePoint d))).toReal) ^ 2) := by
  let ν0 : PMF (LatticePoint d) := (discreteMatrixKernel p 0).toPMF
  let μn : Measure (LatticePoint d) := ((discreteMatrixKernel p ^ n) (0 : LatticePoint d))
  have hμn :
      ((Kernel.translate ν0.toMeasure ^ n) (0 : LatticePoint d)) = μn := by
    -- Proof comment: translation invariance identifies the whole base kernel with the
    -- convolution kernel driven by its origin row, so their `n`-step origin laws coincide.
    simpa [ν0, μn] using
      congrArg
        (fun κ : Kernel (LatticePoint d) (LatticePoint d) ↦
          (κ ^ n) (0 : LatticePoint d))
        (translationInvariantDiscreteKernel_eq_translate
          (p := p) htranslation)
  have hconv :
      (μn ∗ (μn.map (fun x : LatticePoint d ↦ -x))) ({0} : Set (LatticePoint d)) =
        ∑' z : LatticePoint d,
          Kernel.translate (μn.map (fun x : LatticePoint d ↦ -x)) z
              ({0} : Set (LatticePoint d)) *
            μn ({z} : Set (LatticePoint d)) := by
    -- Proof comment: evaluate the convolution as kernel composition and then expand the kernel
    -- integral into the countable singleton-mass series.
    rw [← Kernel.translate_comp_measure
      (μ := μn) (ν := μn.map (fun x : LatticePoint d ↦ -x))]
    rw [Measure.bind_apply (measurableSet_singleton (0 : LatticePoint d)) (Kernel.aemeasurable _)]
    simpa [mul_comm] using
      (MeasureTheory.lintegral_countable'
        (μ := μn)
        (f := fun z : LatticePoint d ↦
          Kernel.translate (μn.map (fun x : LatticePoint d ↦ -x)) z
            ({0} : Set (LatticePoint d))))
  have hreflected :
      ∀ z : LatticePoint d,
        Kernel.translate (μn.map (fun x : LatticePoint d ↦ -x)) z
            ({0} : Set (LatticePoint d)) =
          μn ({z} : Set (LatticePoint d)) := by
    intro z
    -- Proof comment: the reflected law assigns mass to `{-z}` exactly when the original law
    -- assigns mass to `{z}`.
    rw [Kernel.translate_apply, Measure.dirac_conv]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (0 : LatticePoint d))]
    have hpreimage_add :
        (fun x : LatticePoint d ↦ z + x) ⁻¹' ({0} : Set (LatticePoint d)) =
          ({-z} : Set (LatticePoint d)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact eq_neg_iff_add_eq_zero.mpr (by simpa [add_comm] using hx)
      · intro hx
        exact by simpa [add_comm] using (eq_neg_iff_add_eq_zero.mp hx)
    rw [hpreimage_add]
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton (-z))]
    have hpreimage_neg :
        (fun x : LatticePoint d ↦ -x) ⁻¹' ({-z} : Set (LatticePoint d)) =
          ({z} : Set (LatticePoint d)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact neg_injective hx
      · intro hx
        simpa [hx]
    rw [hpreimage_neg]
  rw [differenceStepMatrix, latticeConvolutionStepMatrixKernel_eq]
  rw [differenceKernelPow_origin_eq_conv_originLaw (ν := ν0) n]
  rw [hμn, hconv]
  rw [ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun z ↦ ?_
    rw [hreflected z, ENNReal.toReal_mul]
    ring
  · intro z
    rw [hreflected z]
    exact ENNReal.mul_ne_top
      (measure_ne_top μn ({z} : Set (LatticePoint d)))
      (measure_ne_top μn ({z} : Set (LatticePoint d)))

/-- The `n`-step singleton mass of a translation-invariant lattice
kernel only depends on the displacement `y - x`. -/
private lemma translationInvariantDiscreteKernel_pow_apply_singleton_eq_originMass
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    (htranslation : IsTranslationInvariantStepMatrix p)
    [IsMarkovKernel (discreteMatrixKernel p)]
    (n : ℕ) (x y : LatticePoint d) :
    ((discreteMatrixKernel p ^ n) x) ({y} : Set (LatticePoint d)) =
      ((discreteMatrixKernel p ^ n) (0 : LatticePoint d)) ({y - x} : Set (LatticePoint d)) := by
  let ν : Measure (LatticePoint d) := ((discreteMatrixKernel p 0).toPMF.toMeasure)
  have hkernel : discreteMatrixKernel p = Kernel.translate ν := by
    -- Proof comment: a translation-invariant discrete kernel is determined by its origin row.
    symm
    simpa [ν] using
      (translationInvariantDiscreteKernel_eq_translate
        (p := p) htranslation)
  -- Proof comment: rewrite the kernel as the convolution kernel of the origin row and then use
  -- the already-proved translation formula for powers of convolution kernels.
  rw [hkernel]
  simpa [ν] using
    Kernel.translate_pow_apply_singleton (μ := ν) n x y

/-- On a countable discrete state space, integrating singleton rows of
a kernel is the same as summing the singleton masses against the source measure. -/
private lemma lintegralKernelApplySingleton_eq_tsum
    {S : Type*} [MeasurableSpace S] [DiscreteMeasurableSpace S] [Countable S]
    (κ : Kernel S S) (μ : Measure S) (w : S) :
    ∫⁻ c, κ c ({w} : Set S) ∂μ =
      ∑' c : S, κ c ({w} : Set S) * μ ({c} : Set S) := by
  -- Proof comment: on a countable discrete space, `lintegral_countable'` turns the kernel
  -- integral into the singleton-mass series directly.
  simpa [mul_comm] using
    (MeasureTheory.lintegral_countable' (μ := μ)
      (f := fun c : S ↦ κ c ({w} : Set S)))

/-- Reindexing a lattice series by negation preserves its sum. -/
private lemma tsum_comp_neg
    {d : ℕ} {f : LatticePoint d → ℝ} :
    ∑' z : LatticePoint d, f (-z) = ∑' z : LatticePoint d, f z := by
  -- Proof comment: negation is a bijection of the lattice, so reindexing by `z ↦ -z` preserves
  -- the sum.
  simpa using ((Equiv.neg (LatticePoint d)).tsum_eq (f := f)).symm

/-- Splitting an origin return mass at times `m` and `k` gives a
real-valued cross-sum over intermediate lattice points. -/
private lemma baseReturnMassSplit_toReal_eq_crossSum
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    (htranslation : IsTranslationInvariantStepMatrix p)
    [IsMarkovKernel (discreteMatrixKernel p)]
    (m k : ℕ) :
    (((discreteMatrixKernel p ^ (m + k)) (0 : LatticePoint d)
      ({0} : Set (LatticePoint d))).toReal) =
      ∑' z : LatticePoint d,
        (((discreteMatrixKernel p ^ m) (0 : LatticePoint d) ({z} : Set (LatticePoint d))).toReal) *
          (((discreteMatrixKernel p ^ k) (0 : LatticePoint d) ({-z} : Set (LatticePoint d))).toReal) := by
  let κ : Kernel (LatticePoint d) (LatticePoint d) := discreteMatrixKernel p
  -- Proof comment: expand the split time `(m + k)` by Chapman-Kolmogorov, convert the resulting
  -- kernel integral into a countable singleton series, and then transport the `k`-step factor
  -- back to the origin row by translation invariance.
  rw [Kernel.pow_add_apply_eq_lintegral κ m k (0 : LatticePoint d) (measurableSet_singleton 0)]
  rw [lintegralKernelApplySingleton_eq_tsum (κ := κ ^ k) ((κ ^ m) (0 : LatticePoint d))
    (0 : LatticePoint d)]
  rw [ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun z ↦ ?_
    rw [ENNReal.toReal_mul]
    rw [translationInvariantDiscreteKernel_pow_apply_singleton_eq_originMass
      (p := p) htranslation k z (0 : LatticePoint d)]
    simp [κ, mul_comm]
  · intro z
    exact ENNReal.mul_ne_top
      (measure_ne_top ((κ ^ k) z) ({0} : Set (LatticePoint d)))
      (measure_ne_top ((κ ^ m) (0 : LatticePoint d)) ({z} : Set (LatticePoint d)))

/-- Even return masses of the base walk are bounded by the diagonal
return masses of the free difference walk. -/
private lemma baseEvenReturnMass_toReal_le_differenceReturnMass
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    (htranslation : IsTranslationInvariantStepMatrix p)
    [IsMarkovKernel (discreteMatrixKernel p)]
    (n : ℕ) :
    (((discreteMatrixKernel p ^ (2 * n)) (0 : LatticePoint d)
      ({0} : Set (LatticePoint d))).toReal) ≤
      (((discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^ n)
        (0 : LatticePoint d) ({0} : Set (LatticePoint d))).toReal) := by
  let a : LatticePoint d → ℝ :=
    fun z ↦ (((discreteMatrixKernel p ^ n) (0 : LatticePoint d)
      ({z} : Set (LatticePoint d))).toReal)
  have ha_nonneg : ∀ z : LatticePoint d, 0 ≤ a z := by
    intro z
    exact ENNReal.toReal_nonneg
  have ha_le_one : ∀ z : LatticePoint d, a z ≤ 1 := by
    intro z
    simpa [a, MeasureTheory.measureReal_def] using
      (measureReal_le_one (μ := (discreteMatrixKernel p ^ n) (0 : LatticePoint d))
        (s := ({z} : Set (LatticePoint d))))
  have hsummableMass : Summable a := by
    simpa [a, MeasureTheory.Measure.toPMF_apply] using
      (ENNReal.summable_toReal
        (f := fun z : LatticePoint d ↦ ((discreteMatrixKernel p ^ n) (0 : LatticePoint d)).toPMF z)
        (by simp))
  have hsquare : Summable (fun z : LatticePoint d ↦ (a z) ^ 2) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsummableMass
    · intro z
      exact sq_nonneg (a z)
    · intro z
      nlinarith [ha_nonneg z, ha_le_one z]
  have hsquareNeg : Summable (fun z : LatticePoint d ↦ (a (-z)) ^ 2) := by
    exact hsquare.comp_injective (Equiv.neg (LatticePoint d)).injective
  have hsquareAvg :
      Summable (fun z : LatticePoint d ↦ ((a z) ^ 2 + (a (-z)) ^ 2) / 2) := by
    simpa [div_eq_mul_inv, right_distrib] using
      (hsquare.add hsquareNeg).mul_right (1 / 2 : ℝ)
  have hcross : Summable (fun z : LatticePoint d ↦ a z * a (-z)) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hsquareAvg
    · intro z
      exact mul_nonneg (ha_nonneg z) (ha_nonneg (-z))
    · intro z
      nlinarith [sq_nonneg (a z - a (-z))]
  have hsum_le :
      (∑' z : LatticePoint d, a z * a (-z)) ≤
        ∑' z : LatticePoint d, ((a z) ^ 2 + (a (-z)) ^ 2) / 2 := by
    exact hasSum_le
      (fun z ↦ by nlinarith [sq_nonneg (a z - a (-z))])
      hcross.hasSum hsquareAvg.hasSum
  have hsquareAvg_eq :
      (∑' z : LatticePoint d, ((a z) ^ 2 + (a (-z)) ^ 2) / 2) =
        ∑' z : LatticePoint d, (a z) ^ 2 := by
    have hsquareSum : Summable (fun z : LatticePoint d ↦ (a z) ^ 2 + (a (-z)) ^ 2) :=
      hsquare.add hsquareNeg
    have hsquareNeg_eq :
        (∑' z : LatticePoint d, (a (-z)) ^ 2) = ∑' z : LatticePoint d, (a z) ^ 2 := by
      simpa using (tsum_comp_neg (f := fun z : LatticePoint d ↦ (a z) ^ 2))
    calc
      (∑' z : LatticePoint d, ((a z) ^ 2 + (a (-z)) ^ 2) / 2)
          = ((∑' z : LatticePoint d, ((a z) ^ 2 + (a (-z)) ^ 2))) / 2 := by
              simpa [div_eq_mul_inv] using hsquareSum.tsum_mul_right (1 / 2 : ℝ)
      _ = ((∑' z : LatticePoint d, (a z) ^ 2) +
            (∑' z : LatticePoint d, (a (-z)) ^ 2)) / 2 := by
              rw [Summable.tsum_add hsquare hsquareNeg]
      _ = ((∑' z : LatticePoint d, (a z) ^ 2) +
            (∑' z : LatticePoint d, (a z) ^ 2)) / 2 := by
              rw [hsquareNeg_eq]
      _ = ∑' z : LatticePoint d, (a z) ^ 2 := by
              ring
  -- Proof comment: expand the even return mass as the cross-sum `a_z a_{-z}`, compare each
  -- term by AM-GM, and then identify the resulting square-sum with the difference return mass.
  calc
    (((discreteMatrixKernel p ^ (2 * n)) (0 : LatticePoint d)
      ({0} : Set (LatticePoint d))).toReal)
        = ∑' z : LatticePoint d, a z * a (-z) := by
            simpa [a, two_mul] using
              baseReturnMassSplit_toReal_eq_crossSum (p := p) htranslation n n
    _ ≤ ∑' z : LatticePoint d, ((a z) ^ 2 + (a (-z)) ^ 2) / 2 := hsum_le
    _ = ∑' z : LatticePoint d, (a z) ^ 2 := hsquareAvg_eq
    _ =
        (((discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^ n)
          (0 : LatticePoint d) ({0} : Set (LatticePoint d))).toReal) := by
            symm
            simpa [a] using
              differenceReturnMass_toReal_eq_squareSum (p := p) htranslation n

/-- Odd return masses of the base walk are bounded by the arithmetic
mean of two consecutive diagonal return masses of the free difference walk. -/
private lemma baseOddReturnMass_toReal_le_differenceReturnPairAverage
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    (htranslation : IsTranslationInvariantStepMatrix p)
    [IsMarkovKernel (discreteMatrixKernel p)]
    (n : ℕ) :
    (((discreteMatrixKernel p ^ (2 * n + 1)) (0 : LatticePoint d)
      ({0} : Set (LatticePoint d))).toReal) ≤
      ((((discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^ n)
        (0 : LatticePoint d) ({0} : Set (LatticePoint d))).toReal) +
        (((discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^
          (n + 1)) (0 : LatticePoint d) ({0} : Set (LatticePoint d))).toReal)) / 2 := by
  let a : LatticePoint d → ℝ :=
    fun z ↦ (((discreteMatrixKernel p ^ n) (0 : LatticePoint d)
      ({z} : Set (LatticePoint d))).toReal)
  let b : LatticePoint d → ℝ :=
    fun z ↦ (((discreteMatrixKernel p ^ (n + 1)) (0 : LatticePoint d)
      ({z} : Set (LatticePoint d))).toReal)
  have ha_nonneg : ∀ z : LatticePoint d, 0 ≤ a z := by
    intro z
    exact ENNReal.toReal_nonneg
  have hb_nonneg : ∀ z : LatticePoint d, 0 ≤ b z := by
    intro z
    exact ENNReal.toReal_nonneg
  have ha_le_one : ∀ z : LatticePoint d, a z ≤ 1 := by
    intro z
    simpa [a, MeasureTheory.measureReal_def] using
      (measureReal_le_one (μ := (discreteMatrixKernel p ^ n) (0 : LatticePoint d))
        (s := ({z} : Set (LatticePoint d))))
  have hb_le_one : ∀ z : LatticePoint d, b z ≤ 1 := by
    intro z
    simpa [b, MeasureTheory.measureReal_def] using
      (measureReal_le_one (μ := (discreteMatrixKernel p ^ (n + 1)) (0 : LatticePoint d))
        (s := ({z} : Set (LatticePoint d))))
  have ha_summable : Summable a := by
    simpa [a, MeasureTheory.Measure.toPMF_apply] using
      (ENNReal.summable_toReal
        (f := fun z : LatticePoint d ↦ ((discreteMatrixKernel p ^ n) (0 : LatticePoint d)).toPMF z)
        (by simp))
  have hb_summable : Summable b := by
    simpa [b, MeasureTheory.Measure.toPMF_apply] using
      (ENNReal.summable_toReal
        (f := fun z : LatticePoint d ↦ ((discreteMatrixKernel p ^ (n + 1)) (0 : LatticePoint d)).toPMF z)
        (by simp))
  have ha_square : Summable (fun z : LatticePoint d ↦ (a z) ^ 2) := by
    refine Summable.of_nonneg_of_le ?_ ?_ ha_summable
    · intro z
      exact sq_nonneg (a z)
    · intro z
      nlinarith [ha_nonneg z, ha_le_one z]
  have hb_square : Summable (fun z : LatticePoint d ↦ (b z) ^ 2) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hb_summable
    · intro z
      exact sq_nonneg (b z)
    · intro z
      nlinarith [hb_nonneg z, hb_le_one z]
  have hb_square_neg : Summable (fun z : LatticePoint d ↦ (b (-z)) ^ 2) := by
    exact hb_square.comp_injective (Equiv.neg (LatticePoint d)).injective
  have hpairAvg :
      Summable (fun z : LatticePoint d ↦ ((a z) ^ 2 + (b (-z)) ^ 2) / 2) := by
    simpa [div_eq_mul_inv, right_distrib] using
      (ha_square.add hb_square_neg).mul_right (1 / 2 : ℝ)
  have hcross : Summable (fun z : LatticePoint d ↦ a z * b (-z)) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hpairAvg
    · intro z
      exact mul_nonneg (ha_nonneg z) (hb_nonneg (-z))
    · intro z
      nlinarith [sq_nonneg (a z - b (-z))]
  have hsum_le :
      (∑' z : LatticePoint d, a z * b (-z)) ≤
        ∑' z : LatticePoint d, ((a z) ^ 2 + (b (-z)) ^ 2) / 2 := by
    exact hasSum_le
      (fun z ↦ by nlinarith [sq_nonneg (a z - b (-z))])
      hcross.hasSum hpairAvg.hasSum
  have hpairAvg_eq :
      (∑' z : LatticePoint d, ((a z) ^ 2 + (b (-z)) ^ 2) / 2) =
        (((∑' z : LatticePoint d, (a z) ^ 2) +
          (∑' z : LatticePoint d, (b z) ^ 2)) / 2) := by
    have hpairSum : Summable (fun z : LatticePoint d ↦ (a z) ^ 2 + (b (-z)) ^ 2) :=
      ha_square.add hb_square_neg
    have hb_square_neg_eq :
        (∑' z : LatticePoint d, (b (-z)) ^ 2) = ∑' z : LatticePoint d, (b z) ^ 2 := by
      simpa using (tsum_comp_neg (f := fun z : LatticePoint d ↦ (b z) ^ 2))
    calc
      (∑' z : LatticePoint d, ((a z) ^ 2 + (b (-z)) ^ 2) / 2)
          = ((∑' z : LatticePoint d, ((a z) ^ 2 + (b (-z)) ^ 2))) / 2 := by
              simpa [div_eq_mul_inv] using hpairSum.tsum_mul_right (1 / 2 : ℝ)
      _ = ((∑' z : LatticePoint d, (a z) ^ 2) +
            (∑' z : LatticePoint d, (b (-z)) ^ 2)) / 2 := by
              rw [Summable.tsum_add ha_square hb_square_neg]
      _ = ((∑' z : LatticePoint d, (a z) ^ 2) +
            (∑' z : LatticePoint d, (b z) ^ 2)) / 2 := by
              rw [hb_square_neg_eq]
  -- Proof comment: the odd return mass is the mixed cross-sum `a_z b_{-z}`. Pointwise AM-GM
  -- bounds this by the average of the two square-sums, which are exactly the consecutive
  -- difference return masses at times `n` and `n + 1`.
  calc
    (((discreteMatrixKernel p ^ (2 * n + 1)) (0 : LatticePoint d)
      ({0} : Set (LatticePoint d))).toReal)
        = ∑' z : LatticePoint d, a z * b (-z) := by
            simpa [a, b, two_mul, Nat.add_assoc, Nat.succ_eq_add_one] using
              baseReturnMassSplit_toReal_eq_crossSum (p := p) htranslation n (n + 1)
    _ ≤ ∑' z : LatticePoint d, ((a z) ^ 2 + (b (-z)) ^ 2) / 2 := hsum_le
    _ = (((∑' z : LatticePoint d, (a z) ^ 2) +
          (∑' z : LatticePoint d, (b z) ^ 2)) / 2) := hpairAvg_eq
    _ =
        ((((discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^ n)
          (0 : LatticePoint d) ({0} : Set (LatticePoint d))).toReal) +
          (((discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^
            (n + 1)) (0 : LatticePoint d) ({0} : Set (LatticePoint d))).toReal)) / 2 := by
            have ha_square_eq :
                (∑' z : LatticePoint d, (a z) ^ 2) =
                  (((discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^ n)
                    (0 : LatticePoint d) ({0} : Set (LatticePoint d))).toReal) := by
              symm
              simpa only [a] using
                differenceReturnMass_toReal_eq_squareSum (p := p) htranslation n
            have hb_square_eq :
                (∑' z : LatticePoint d, (b z) ^ 2) =
                  (((discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^
                    (n + 1)) (0 : LatticePoint d) ({0} : Set (LatticePoint d))).toReal) := by
              symm
              simpa only [b] using
                differenceReturnMass_toReal_eq_squareSum (p := p) htranslation (n + 1)
            rw [ha_square_eq, hb_square_eq]

/-- Recurrence of the base walk forces recurrence of the origin for
the canonical free difference walk. -/
private theorem differenceOriginRecurrent_of_baseRecurrent
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    {P : LatticePoint d → ProbabilityMeasure Ω} {X : ℕ → Ω → LatticePoint d}
    {Ωq : Type*} [MeasurableSpace Ωq]
    {Pq : LatticePoint d → ProbabilityMeasure Ωq} {Xq : ℕ → Ωq → LatticePoint d}
    [IsMarkovKernel (discreteMatrixKernel p)]
    [IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel p ^ n) P X]
    [Kernel.IsIrreducible (Measure.count : Measure (LatticePoint d)) (discreteMatrixKernel p)]
    [IsMarkovProcessRealization
      (fun n ↦ discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^ n)
      Pq Xq]
    (htranslation : IsTranslationInvariantStepMatrix p)
    (hrec : IsRecurrentMarkovChain P X) :
    IsRecurrentState Pq Xq (0 : LatticePoint d) := by
  let ν0 : PMF (LatticePoint d) := (discreteMatrixKernel p 0).toPMF
  let baseMass : ℕ → ENNReal :=
    fun n ↦ ((discreteMatrixKernel p ^ n) (0 : LatticePoint d)) ({0} : Set (LatticePoint d))
  let diffMass : ℕ → ENNReal :=
    fun n ↦
      ((discreteMatrixKernel (differenceStepMatrix ν0) ^ n) (0 : LatticePoint d))
        ({0} : Set (LatticePoint d))
  let hbaseReal :
      IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel p ^ n) P X := inferInstance
  let hdiffReal :
      IsMarkovProcessRealization
        (fun n ↦ discreteMatrixKernel (differenceStepMatrix ν0) ^ n) Pq Xq := inferInstance
  let hbaseProc : IsStochasticProcess X := fun n ↦ hbaseReal.measurable_process n
  let hdiffProc : IsStochasticProcess Xq := fun n ↦ hdiffReal.measurable_process n
  have hbase_series_top : ∑' n : ℕ, baseMass n = ⊤ := by
    have htop :
        greenFunction P X (0 : LatticePoint d) (0 : LatticePoint d) = ⊤ :=
      greenFunctionSelf_eq_top_of_isRecurrentState
        (κ := fun n ↦ discreteMatrixKernel p ^ n) (P := P) (X := X)
        (0 : LatticePoint d) (hrec 0)
    have hseries :
        ∑' n : ℕ, (P (0 : LatticePoint d) : Measure Ω) {ω | X n ω = (0 : LatticePoint d)} = ⊤ := by
      simpa [greenFunction_eq_tsum_stateProbabilities P X hbaseProc (0 : LatticePoint d)
        (0 : LatticePoint d)] using htop
    calc
      ∑' n : ℕ, baseMass n
          = ∑' n : ℕ,
              (P (0 : LatticePoint d) : Measure Ω) {ω | X n ω = (0 : LatticePoint d)} := by
                refine tsum_congr fun n ↦ ?_
                have hpreimage :
                    {ω | X n ω = (0 : LatticePoint d)} =
                      X n ⁻¹' ({(0 : LatticePoint d)} : Set (LatticePoint d)) := by
                  ext ω
                  simp
                calc
                  baseMass n = ((discreteMatrixKernel p ^ n) (0 : LatticePoint d))
                      ({(0 : LatticePoint d)} : Set (LatticePoint d)) := rfl
                  _ = ((P (0 : LatticePoint d) : Measure Ω).map (X n))
                        ({(0 : LatticePoint d)} : Set (LatticePoint d)) := by
                          rw [← hbaseReal.transition_eq (0 : LatticePoint d) n]
                  _ = (P (0 : LatticePoint d) : Measure Ω) {ω | X n ω = (0 : LatticePoint d)} := by
                          simpa [hpreimage] using
                            (Measure.map_apply
                              (μ := (P (0 : LatticePoint d) : Measure Ω))
                              (f := X n)
                              (s := ({(0 : LatticePoint d)} : Set (LatticePoint d)))
                              (hbaseReal.measurable_process n)
                              (MeasurableSet.singleton (0 : LatticePoint d)))
      _ = ⊤ := hseries
  by_contra hnotrec
  have hdiff_series_ne_top : ∑' n : ℕ, diffMass n ≠ ⊤ := by
    intro htop
    apply hnotrec
    apply isRecurrentState_of_greenFunctionSelf_eq_top
      (κ := fun n ↦ discreteMatrixKernel (differenceStepMatrix ν0) ^ n)
      (P := Pq) (X := Xq) (0 : LatticePoint d)
    have hseries :
        ∑' n : ℕ,
          (Pq (0 : LatticePoint d) : Measure Ωq) {ω | Xq n ω = (0 : LatticePoint d)} = ⊤ := by
      calc
        ∑' n : ℕ,
            (Pq (0 : LatticePoint d) : Measure Ωq) {ω | Xq n ω = (0 : LatticePoint d)}
            = ∑' n : ℕ, diffMass n := by
                refine tsum_congr fun n ↦ ?_
                have hpreimage :
                    {ω | Xq n ω = (0 : LatticePoint d)} =
                      Xq n ⁻¹' ({(0 : LatticePoint d)} : Set (LatticePoint d)) := by
                  ext ω
                  simp
                calc
                  (Pq (0 : LatticePoint d) : Measure Ωq) {ω | Xq n ω = (0 : LatticePoint d)}
                      = ((Pq (0 : LatticePoint d) : Measure Ωq).map (Xq n))
                          ({(0 : LatticePoint d)} : Set (LatticePoint d)) := by
                            simpa [hpreimage] using
                              (Measure.map_apply
                                (μ := (Pq (0 : LatticePoint d) : Measure Ωq))
                                (f := Xq n)
                                (s := ({(0 : LatticePoint d)} : Set (LatticePoint d)))
                                (hdiffReal.measurable_process n)
                                (MeasurableSet.singleton (0 : LatticePoint d))).symm
                  _ = ((discreteMatrixKernel (differenceStepMatrix ν0) ^ n) (0 : LatticePoint d))
                        ({(0 : LatticePoint d)} : Set (LatticePoint d)) := by
                          rw [hdiffReal.transition_eq (0 : LatticePoint d) n]
                  _ = diffMass n := rfl
        _ = ⊤ := htop
    simpa [greenFunction_eq_tsum_stateProbabilities Pq Xq hdiffProc (0 : LatticePoint d)
      (0 : LatticePoint d)] using hseries
  have hdiff_real_summable : Summable (fun n : ℕ ↦ (diffMass n).toReal) :=
    ENNReal.summable_toReal hdiff_series_ne_top
  have hdiff_real_shift_summable :
      Summable (fun n : ℕ ↦ (diffMass (n + 1)).toReal) := by
    simpa using ((_root_.summable_nat_add_iff 1).2 hdiff_real_summable)
  have hbase_even_summable :
      Summable (fun n : ℕ ↦ (baseMass (2 * n)).toReal) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hdiff_real_summable
    · intro n
      exact ENNReal.toReal_nonneg
    · intro n
      exact
        baseEvenReturnMass_toReal_le_differenceReturnMass
          (p := p) htranslation n
  have hbase_odd_majorant_summable :
      Summable (fun n : ℕ ↦ (diffMass n).toReal + (diffMass (n + 1)).toReal) :=
    hdiff_real_summable.add hdiff_real_shift_summable
  have hbase_odd_summable :
      Summable (fun n : ℕ ↦ (baseMass (2 * n + 1)).toReal) := by
    refine Summable.of_nonneg_of_le ?_ ?_ hbase_odd_majorant_summable
    · intro n
      exact ENNReal.toReal_nonneg
    · intro n
      have hcmp :
          (baseMass (2 * n + 1)).toReal ≤
            (((diffMass n).toReal + (diffMass (n + 1)).toReal) / 2) := by
        simpa only [baseMass, diffMass] using
          baseOddReturnMass_toReal_le_differenceReturnPairAverage
            (p := p) htranslation n
      have hnonneg₀ : 0 ≤ (diffMass n).toReal := ENNReal.toReal_nonneg
      have hnonneg₁ : 0 ≤ (diffMass (n + 1)).toReal := ENNReal.toReal_nonneg
      linarith
  have hbase_real_summable : Summable (fun n : ℕ ↦ (baseMass n).toReal) :=
    Summable.even_add_odd hbase_even_summable hbase_odd_summable
  have hbase_series_eq :
      ∑' n : ℕ, baseMass n = ENNReal.ofReal (∑' n : ℕ, (baseMass n).toReal) := by
    calc
      ∑' n : ℕ, baseMass n
          = ∑' n : ℕ, ENNReal.ofReal ((baseMass n).toReal) := by
              refine tsum_congr fun n ↦ ?_
              exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ = ENNReal.ofReal (∑' n : ℕ, (baseMass n).toReal) := by
            rw [ENNReal.ofReal_tsum_of_nonneg]
            · intro n
              exact ENNReal.toReal_nonneg
            · exact hbase_real_summable
  have hbase_series_ne_top : ∑' n : ℕ, baseMass n ≠ ⊤ := by
    rw [hbase_series_eq]
    exact ENNReal.ofReal_ne_top
  exact hbase_series_ne_top hbase_series_top

/-- Once the origin is recurrent for the free difference walk,
irreducibility propagates that recurrence to every displacement. -/
private theorem differenceStepMatrix_recurrent_of_originRecurrent
    {d : ℕ} (ν : PMF (LatticePoint d))
    {Ωq : Type*}
    [MeasurableSpace Ωq]
    {Pq : LatticePoint d → ProbabilityMeasure Ωq} {Xq : ℕ → Ωq → LatticePoint d}
    [IsMarkovProcessRealization
      (fun n ↦ discreteMatrixKernel (differenceStepMatrix ν) ^ n) Pq Xq]
    [hIrred : Kernel.IsIrreducible
      (Measure.count : Measure (LatticePoint d))
      (discreteMatrixKernel (differenceStepMatrix ν))]
    (horigin : IsRecurrentState Pq Xq (0 : LatticePoint d)) :
    IsRecurrentMarkovChain Pq Xq := by
  let hqreal :
      IsMarkovProcessRealization
        (fun n ↦ discreteMatrixKernel (differenceStepMatrix ν) ^ n) Pq Xq := inferInstance
  let hqproc : IsStochasticProcess Xq := fun n ↦ hqreal.measurable_process n
  have hirr : IsIrreducibleMarkovChain Pq Xq :=
    isIrreducibleMarkovChain_of_discreteMatrixKernel_isIrreducible
      (p := differenceStepMatrix ν) (P := Pq) (X := Xq)
  intro z
  by_cases hz : z = 0
  · subst hz
    simpa using horigin
  · have hgreen_pos : 0 < greenFunctionFrom Pq Xq 1 (0 : LatticePoint d) z := by
      exact
        (isIrreducibleMarkovChain_iff_greenFunctionFrom_one_pos_offDiagonal
          (κ := fun n ↦ discreteMatrixKernel (differenceStepMatrix ν) ^ n) Pq Xq).1
          hirr (by simpa [eq_comm] using hz)
    have hhit_pos : 0 < everHitsProbability Pq Xq (0 : LatticePoint d) z := by
      exact (greenFunctionFrom_one_pos_iff_everHitsProbability_pos
        Pq Xq hqproc (0 : LatticePoint d) z).1 hgreen_pos
    -- Proof comment: irreducibility provides positive communication from `0` to `z`, and
    -- the recurrence communication law transports recurrence along that positive-probability connection.
    exact
      _root_.ProbabilityTheory.IsRecurrentState.of_hit_pos
        (P := Pq) (X := Xq)
        (κ := fun n ↦ discreteMatrixKernel (differenceStepMatrix ν) ^ n)
        horigin hhit_pos

/-- Every realization of the free difference walk is recurrent when the base lattice walk
is recurrent, translation invariant, aperiodic, and irreducible with respect to counting measure. -/
theorem differenceStepMatrix_recurrent_of_baseRecurrent
    {d : ℕ} (p : LatticePoint d → LatticePoint d → ENNReal)
    {P : LatticePoint d → ProbabilityMeasure Ω} {X : ℕ → Ω → LatticePoint d}
    {Ωq : Type*} [MeasurableSpace Ωq]
    {Pq : LatticePoint d → ProbabilityMeasure Ωq} {Xq : ℕ → Ωq → LatticePoint d}
    [hMarkov : IsMarkovKernel (discreteMatrixKernel p)]
    [IsMarkovProcessRealization (fun n ↦ discreteMatrixKernel p ^ n) P X]
    [Kernel.IsIrreducible (Measure.count : Measure (LatticePoint d)) (discreteMatrixKernel p)]
    [hDiffReal : IsMarkovProcessRealization
      (fun n ↦
        discreteMatrixKernel (differenceStepMatrix ((discreteMatrixKernel p 0).toPMF)) ^ n)
      Pq Xq]
    (htranslation : IsTranslationInvariantStepMatrix p)
    (hrec : IsRecurrentMarkovChain P X)
    (haperiodic : IsAperiodic (discreteMatrixKernel p)) :
    IsRecurrentMarkovChain Pq Xq := by
  let ν0 : PMF (LatticePoint d) := (discreteMatrixKernel p 0).toPMF
  have horigin : IsRecurrentState Pq Xq (0 : LatticePoint d) :=
    differenceOriginRecurrent_of_baseRecurrent
      (p := p) (P := P) (X := X) (Pq := Pq) (Xq := Xq)
      htranslation hrec
  have hIrred :
      Kernel.IsIrreducible
        (Measure.count : Measure (LatticePoint d))
        (discreteMatrixKernel (differenceStepMatrix ν0)) :=
    differenceStepMatrix_isIrreducible_of_aperiodic
      (p := p) htranslation haperiodic
  -- Proof comment: once recurrence at the origin is established, irreducibility of the canonical
  -- difference walk propagates it to every displacement.
  exact differenceStepMatrix_recurrent_of_originRecurrent (ν := ν0) (hIrred := hIrred) horigin

/-- In a recurrent free difference walk, positive-time reachability of zero from every
displacement implies almost-sure positive-time hitting of zero from every displacement. -/
lemma freeDifference_everHitsZero_eq_one
    {d : ℕ} (ν : PMF (LatticePoint d))
    {Pq : LatticePoint d → ProbabilityMeasure Ω'} {Xq : ℕ → Ω' → LatticePoint d}
    [hReal : IsMarkovProcessRealization
      (fun n ↦ discreteMatrixKernel (differenceStepMatrix ν) ^ n) Pq Xq]
    (hqrec : IsRecurrentMarkovChain Pq Xq)
    (hqreachesZero :
      ∀ z : LatticePoint d,
        ∃ n : ℕ, 0 < n ∧
          0 < (discreteMatrixKernel (differenceStepMatrix ν) ^ n) z
            ({0} : Set (LatticePoint d))) :
    ∀ z : LatticePoint d, everHitsProbability Pq Xq z 0 = 1 := by
  intro z
  rcases hqreachesZero z with ⟨n, hn, hmass⟩
  have hhit_pos : 0 < everHitsProbability Pq Xq z 0 :=
    everHitsProbability_pos_of_positiveStepMass
      (κ := fun m ↦ discreteMatrixKernel (differenceStepMatrix ν) ^ m)
      (P := Pq) (X := Xq) hn hmass
  -- Proof comment: the chain is recurrent at the starting displacement `z`, and the positive
  -- finite-time step mass gives a positive ever-hit probability, which is then one by the
  -- recurrence communication law.
  exact
    _root_.ProbabilityTheory.IsRecurrentState.hit_prob_eq_one
      (P := Pq) (X := Xq)
      (κ := fun m ↦ discreteMatrixKernel (differenceStepMatrix ν) ^ m)
      (hqrec z) hhit_pos

end ProbabilityTheory
