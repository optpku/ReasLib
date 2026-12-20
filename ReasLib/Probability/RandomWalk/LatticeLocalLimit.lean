/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.RandomWalk.LatticeFourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local limit for lattice return probabilities

For the symmetric simple random walk on `ℤ^D` with `D > 0`, the probability of
being at the origin after `2n` steps, multiplied by `n^(D/2)`, converges to
`2 * (4π / D)^(-D/2)`.

Fourier inversion expresses the even return probability as an integral of the
one-step Fourier symbol raised to the `2n`-th power. The two regions where the
symbol has modulus near one give equal Gaussian contributions after rescaling.
The integral over the rest of the frequency cube decays exponentially.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 17.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ProbabilityTheory Pointwise RealInnerProductSpace

noncomputable section

namespace ProbabilityTheory

/-- The even return probability at the origin is the normalized integral of the even
power of the real simple-walk symbol over the frequency cube. -/
private lemma symmetricSimpleRandomWalkOriginMass_eq_symbolIntegral
    {D n : ℕ} [NeZero D] :
    ((((Kernel.translate ((symmetricSimpleRandomWalkStepPMF D).toMeasure) ^ (2 * n))
        (0 : LatticePoint D)).real ({0} : Set (LatticePoint D)))) =
      ((2 * Real.pi) ^ D)⁻¹ *
        ∫ t in latticeFrequencyCube D, simpleWalkSymbol D t ^ (2 * n) ∂volume := by
  -- Proof comment: this is only a notational repackaging of the established cube-integral formula.
  simpa [simpleWalkSymbol] using
    symmetricSimpleRandomWalkOriginMass_eq_cubeIntegral (D := D) (n := n)

/-- The Gaussian exponent arising after the rescaling step is the
standard squared-norm exponent on `ℝ^D`. -/
private lemma simpleWalkGaussianExponent_eq_norm
    {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) :
    -((∑ i : Fin D, u i ^ 2) / D) = -(1 / (D : ℝ)) * ‖u‖ ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = ∑ i : Fin D, u i ^ 2 := by
    -- Proof comment: on Euclidean space, the squared norm is the sum of the squared coordinates.
    simpa [sq_abs] using (EuclideanSpace.norm_sq_eq u)
  -- Proof comment: once the norm-square identity is in place, the exponent is a direct algebraic
  -- rewrite from division to multiplication by `D⁻¹`.
  rw [div_eq_mul_inv, ← hnorm]
  ring

/-- The Gaussian limit profile integrates to the expected
`(π D)^(D/2)` mass on `ℝ^D`. -/
private lemma simpleWalkGaussianIntegral_eq
    {D : ℕ} [NeZero D] :
    ∫ u : EuclideanSpace ℝ (Fin D), Real.exp (-((∑ i : Fin D, u i ^ 2) / D)) =
      (Real.pi * D) ^ ((D : ℝ) / 2) := by
  have hD0 : (D : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne D)
  have hb : 0 < (1 / (D : ℝ)) := by
    positivity
  calc
    ∫ u : EuclideanSpace ℝ (Fin D), Real.exp (-((∑ i : Fin D, u i ^ 2) / D))
      = ∫ u : EuclideanSpace ℝ (Fin D), Real.exp (-(1 / (D : ℝ)) * ‖u‖ ^ 2) := by
          refine integral_congr_ae ?_
          filter_upwards with u
          rw [simpleWalkGaussianExponent_eq_norm]
    _ = (Real.pi / (1 / (D : ℝ))) ^
          ((Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) : ℝ) / 2) := by
          -- Proof comment: this is the standard multivariate Gaussian integral in Euclidean
          -- space with variance parameter `D`.
          simpa using
            (GaussianFourier.integral_rexp_neg_mul_sq_norm
              (V := EuclideanSpace ℝ (Fin D)) hb)
    _ = (Real.pi * D) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) : ℝ) / 2) := by
          congr 1
          field_simp [hD0]
    _ = (Real.pi * D) ^ ((D : ℝ) / 2) := by
          simp

/-- The coordinate model of the frequency cube `[-π, π)^D`. -/
private def coordinateFrequencyCube (D : ℕ) : Set (Fin D → ℝ) :=
  {x : Fin D → ℝ | ∀ i, x i ∈ Set.Ico (-Real.pi) Real.pi}

/-- The coordinate frequency cube is measurable. -/
private lemma measurableSet_coordinateFrequencyCube (D : ℕ) :
    MeasurableSet (coordinateFrequencyCube D) := by
  have hPi :
      coordinateFrequencyCube D =
        Set.pi Set.univ (fun _ : Fin D ↦ Set.Ico (-Real.pi) Real.pi) := by
    ext x
    simp [coordinateFrequencyCube, Set.mem_pi]
  rw [hPi]
  refine (measurableSet_pi (s := (Set.univ : Set (Fin D)))
    (t := fun _ : Fin D ↦ Set.Ico (-Real.pi) Real.pi)
    (Set.to_countable (s := (Set.univ : Set (Fin D))))).2 <| Or.inl ?_
  intro i hi
  exact measurableSet_Ico

/-- The coordinate symbol obtained by composing the Euclidean symbol
with `WithLp.toLp`. -/
private def coordinateSimpleWalkSymbol (D : ℕ) (x : Fin D → ℝ) : ℝ :=
  simpleWalkSymbol D (WithLp.toLp 2 x)

/-- The coordinate simple-walk symbol is continuous on `ℝ^D`. -/
private lemma continuous_coordinateSimpleWalkSymbol (D : ℕ) :
    Continuous (coordinateSimpleWalkSymbol D) := by
  -- Proof comment: the coordinate symbol is a constant multiple of a finite sum of coordinatewise
  -- cosine terms.
  have hsum : Continuous fun x : Fin D → ℝ ↦ ∑ i : Fin D, Real.cos (x i) := by
    exact continuous_finsetSum Finset.univ fun i _ ↦
      Real.continuous_cos.comp (continuous_apply i)
  exact hsum.const_mul ((D : ℝ)⁻¹)

/-- The closed coordinate cube `[-π, π]^D` is a finite-volume
bounding region for all peak charts used below. -/
private def closedCoordinateFrequencyCube (D : ℕ) : Set (Fin D → ℝ) :=
  Set.Icc (fun _ : Fin D ↦ -Real.pi) fun _ : Fin D ↦ Real.pi

/-- The closed coordinate cube `[-π, π]^D` has finite Lebesgue
volume. -/
private lemma volume_closedCoordinateFrequencyCube_lt_top (D : ℕ) :
    volume (closedCoordinateFrequencyCube D) < ⊤ := by
  -- Proof comment: the closed cube is a finite product of bounded one-dimensional intervals.
  simpa [closedCoordinateFrequencyCube] using
    (measure_Icc_lt_top
      (μ := (volume : Measure (Fin D → ℝ)))
      (a := fun _ : Fin D ↦ -Real.pi) (b := fun _ : Fin D ↦ Real.pi))

/-- The half-open coordinate cube sits inside the corresponding closed
cube. -/
private lemma coordinateFrequencyCube_subset_closedCoordinateFrequencyCube (D : ℕ) :
    coordinateFrequencyCube D ⊆ closedCoordinateFrequencyCube D := by
  intro x hx
  change (fun _ : Fin D ↦ -Real.pi) ≤ x ∧ x ≤ fun _ : Fin D ↦ Real.pi
  constructor
  · intro i
    exact (hx i).1
  · intro i
    exact (hx i).2.le

/-- Any subset of the closed coordinate cube supports an integrable
`2n`-th power of the coordinate symbol because the symbol is uniformly bounded by `1`. -/
private lemma integrableOn_coordinateSimpleWalkSymbol_pow_of_subset_closedCube
    {D n : ℕ} [NeZero D] {s : Set (Fin D → ℝ)}
    (hs : s ⊆ closedCoordinateFrequencyCube D) :
    IntegrableOn (fun x : Fin D → ℝ ↦ coordinateSimpleWalkSymbol D x ^ (2 * n)) s volume := by
  have hsFinite : volume s < ⊤ := by
    exact
      lt_of_le_of_lt (measure_mono hs) (volume_closedCoordinateFrequencyCube_lt_top D)
  have hsm :
      AEStronglyMeasurable (fun x : Fin D → ℝ ↦ coordinateSimpleWalkSymbol D x ^ (2 * n))
        volume := by
    exact (continuous_coordinateSimpleWalkSymbol D).pow (2 * n) |>.aestronglyMeasurable
  have hbound :
      ∀ᵐ x ∂volume.restrict s,
        ‖coordinateSimpleWalkSymbol D x ^ (2 * n)‖ ≤ (1 : ℝ) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_pow]
    have hsymb : |coordinateSimpleWalkSymbol D x| ≤ 1 := by
      simpa [coordinateSimpleWalkSymbol] using
        (simpleWalkSymbol_abs_le_one (D := D) (t := WithLp.toLp 2 x))
    simpa using (pow_le_one₀ (n := 2 * n) (abs_nonneg _) hsymb)
  -- Proof comment: bounded measurable functions are integrable on finite-measure sets.
  exact Measure.integrableOn_of_bounded (μ := volume) (s := s) hsFinite.ne hsm hbound

/-- The small box around the zero peak in coordinate form. -/
private def zeroPeakBox (D : ℕ) (δ : ℝ) : Set (Fin D → ℝ) :=
  {x : Fin D → ℝ | ∀ i, |x i| ≤ δ}

/-- The negative/positive half-interval used in a zero-peak sign
chart. -/
private def zeroPeakSignInterval (δ : ℝ) (b : Bool) : Set ℝ :=
  if b then Set.Ioc (-δ) 0 else Set.Ico 0 δ

/-- The sign-refined zero-peak chart indexed by one Boolean choice
per coordinate. -/
private def zeroPeakSignBox (D : ℕ) (δ : ℝ) (ε : Fin D → Bool) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun i ↦ zeroPeakSignInterval δ (ε i)

/-- The wrapped boundary chart around the `(-π, …, -π)` peak. -/
private def wrappedPeakBox (D : ℕ) (δ : ℝ) : Set (Fin D → ℝ) :=
  {x : Fin D → ℝ |
    ∀ i, x i ∈ Set.Ico (-Real.pi) (-Real.pi + δ) ∨ x i ∈ Set.Ioc (Real.pi - δ) Real.pi}

/-- The negative/positive boundary-strip interval used in a wrapped
peak sign chart. -/
private def wrappedPeakSignInterval (δ : ℝ) (b : Bool) : Set ℝ :=
  if b then Set.Ioc (Real.pi - δ) Real.pi else Set.Ico (-Real.pi) (-Real.pi + δ)

/-- The sign-refined wrapped peak chart indexed by one Boolean choice
per coordinate. -/
private def wrappedPeakSignBox (D : ℕ) (δ : ℝ) (ε : Fin D → Bool) : Set (Fin D → ℝ) :=
  Set.pi Set.univ fun i ↦ wrappedPeakSignInterval δ (ε i)

/-- The constant `±π` translation vector attached to a sign chart. -/
private def peakSignShift {D : ℕ} (ε : Fin D → Bool) : Fin D → ℝ :=
  fun i ↦ if ε i then -Real.pi else Real.pi

/-- The portion of the half-open coordinate frequency cube outside the zero and wrapped
peak boxes. -/
private def wrappedRemainderBox (D : ℕ) (δ : ℝ) : Set (Fin D → ℝ) :=
  coordinateFrequencyCube D \ (zeroPeakBox D δ ∪ wrappedPeakBox D δ)

/-- The full wrapped peak chart is measurable. -/
private lemma measurableSet_wrappedPeakBox (D : ℕ) (δ : ℝ) :
    MeasurableSet (wrappedPeakBox D δ) := by
  have hPi :
      wrappedPeakBox D δ =
        Set.pi Set.univ
          (fun _ : Fin D ↦ Set.Ico (-Real.pi) (-Real.pi + δ) ∪ Set.Ioc (Real.pi - δ) Real.pi) := by
    ext x
    simp [wrappedPeakBox, Set.mem_pi]
  rw [hPi]
  refine (measurableSet_pi (s := (Set.univ : Set (Fin D)))
    (t := fun _ : Fin D ↦ Set.Ico (-Real.pi) (-Real.pi + δ) ∪ Set.Ioc (Real.pi - δ) Real.pi)
    (Set.to_countable (s := (Set.univ : Set (Fin D))))).2 <| Or.inl ?_
  intro i hi
  exact measurableSet_Ico.union measurableSet_Ioc

/-- Each zero-peak sign box is measurable. -/
private lemma measurableSet_zeroPeakSignBox (D : ℕ) (δ : ℝ) (ε : Fin D → Bool) :
    MeasurableSet (zeroPeakSignBox D δ ε) := by
  -- Proof comment: each coordinate section is a measurable interval, and the index set is finite.
  refine (measurableSet_pi (s := (Set.univ : Set (Fin D)))
    (t := fun i ↦ zeroPeakSignInterval δ (ε i))
    (Set.to_countable (s := (Set.univ : Set (Fin D))))).2 <| Or.inl ?_
  intro i hi
  by_cases h : ε i <;> simp [zeroPeakSignInterval, h]

/-- Each wrapped-peak sign box is measurable. -/
private lemma measurableSet_wrappedPeakSignBox (D : ℕ) (δ : ℝ) (ε : Fin D → Bool) :
    MeasurableSet (wrappedPeakSignBox D δ ε) := by
  -- Proof comment: the wrapped sign boxes are also finite products of measurable intervals.
  refine (measurableSet_pi (s := (Set.univ : Set (Fin D)))
    (t := fun i ↦ wrappedPeakSignInterval δ (ε i))
    (Set.to_countable (s := (Set.univ : Set (Fin D))))).2 <| Or.inl ?_
  intro i hi
  by_cases h : ε i <;> simp [wrappedPeakSignInterval, h]

/-- Opposite zero-peak sign intervals can only meet at the origin. -/
private lemma zeroPeakSignInterval_inter_subset_zero {δ : ℝ} {b c : Bool} (hbc : b ≠ c) :
    zeroPeakSignInterval δ b ∩ zeroPeakSignInterval δ c ⊆ ({0} : Set ℝ) := by
  -- Both half-open sign intervals can contain `0`.
  intro x hx
  cases b <;> cases c
  · cases (hbc rfl)
  · rcases hx with ⟨hx₁, hx₂⟩
    simp [zeroPeakSignInterval] at hx₁ hx₂
    simp [hx₁.1.antisymm hx₂.2]
  · rcases hx with ⟨hx₁, hx₂⟩
    simp [zeroPeakSignInterval] at hx₁ hx₂
    simp [hx₂.1.antisymm hx₁.2]
  · cases (hbc rfl)

/-- Different zero-peak sign boxes are disjoint up to the coordinate
hyperplanes where some coordinate equals `0`. -/
private lemma zeroPeakSignBox_pairwiseAEDisjoint (D : ℕ) (δ : ℝ) :
    Pairwise fun ε η ↦ AEDisjoint volume (zeroPeakSignBox D δ ε) (zeroPeakSignBox D δ η) := by
  classical
  intro ε η hεη
  obtain ⟨i, hi⟩ : ∃ i : Fin D, ε i ≠ η i := by
    by_contra h
    apply hεη
    ext j
    exact by_contra fun hj ↦ h ⟨j, hj⟩
  rw [AEDisjoint]
  refine measure_mono_null (t := Function.eval i ⁻¹' ({0} : Set ℝ)) ?_ ?_
  · intro x hx
    have hxε : ∀ j : Fin D, x j ∈ zeroPeakSignInterval δ (ε j) := by
      simpa [zeroPeakSignBox, Set.mem_pi] using hx.1
    have hxη : ∀ j : Fin D, x j ∈ zeroPeakSignInterval δ (η j) := by
      simpa [zeroPeakSignBox, Set.mem_pi] using hx.2
    have hx0 : x i = 0 := by
      have hsubset := zeroPeakSignInterval_inter_subset_zero (δ := δ) hi ⟨hxε i, hxη i⟩
      simpa using hsubset
    simp [hx0]
  · simpa [MeasureTheory.volume_pi] using
      (Measure.pi_eval_preimage_null (μ := fun _ : Fin D ↦ (volume : Measure ℝ)) (i := i)
        (s := ({0} : Set ℝ)) (by simp))

/-- The wrapped sign intervals for opposite signs are disjoint as
soon as the two peak charts do not overlap. -/
private lemma wrappedPeakSignInterval_disjoint {δ : ℝ} (hδpi : 2 * δ < Real.pi)
    {b c : Bool} (hbc : b ≠ c) :
    Disjoint (wrappedPeakSignInterval δ b) (wrappedPeakSignInterval δ c) := by
  -- Proof comment: opposite boundary strips lie near `-π` and `π`, so `2 * δ < π` separates
  -- them.
  rw [Set.disjoint_left]
  intro x hx hx'
  cases b <;> cases c
  · cases (hbc rfl)
  · simp [wrappedPeakSignInterval] at hx hx'
    linarith
  · simp [wrappedPeakSignInterval] at hx hx'
    linarith
  · cases (hbc rfl)

/-- Different wrapped-peak sign boxes are disjoint when the two peak
charts are separated. -/
private lemma wrappedPeakSignBox_pairwiseDisjoint (D : ℕ) (δ : ℝ) (hδpi : 2 * δ < Real.pi) :
    Pairwise fun ε η ↦ Disjoint (wrappedPeakSignBox D δ ε) (wrappedPeakSignBox D δ η) := by
  classical
  intro ε η hεη
  obtain ⟨i, hi⟩ : ∃ i : Fin D, ε i ≠ η i := by
    by_contra h
    apply hεη
    ext j
    exact by_contra fun hj ↦ h ⟨j, hj⟩
  rw [Set.disjoint_left]
  intro x hxε hxη
  rw [wrappedPeakSignBox, Set.mem_pi] at hxε hxη
  have hxεi : x i ∈ wrappedPeakSignInterval δ (ε i) := hxε i (by simp)
  have hxηi : x i ∈ wrappedPeakSignInterval δ (η i) := hxη i (by simp)
  have hdisj := wrappedPeakSignInterval_disjoint (δ := δ) hδpi hi
  rw [Set.disjoint_left] at hdisj
  exact hdisj hxεi hxηi

/-- The zero box is the closed product interval `[-δ, δ]^D`. -/
private lemma zeroPeakBox_eq_piIcc (D : ℕ) (δ : ℝ) :
    zeroPeakBox D δ = Set.Icc (fun _ : Fin D ↦ -δ) (fun _ : Fin D ↦ δ) := by
  -- Proof comment: both descriptions are coordinatewise `-δ ≤ x i ≤ δ`.
  ext x
  constructor
  · intro hx
    constructor <;> intro i
    · exact (abs_le.mp (hx i)).1
    · exact (abs_le.mp (hx i)).2
  · intro hx i
    exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩

/-- The zero peak box lies in the coordinate frequency cube when the
peak width is smaller than `π`. -/
private lemma zeroPeakBox_subset_coordinateFrequencyCube
    {D : ℕ} {δ : ℝ} (hδpi : 2 * δ < Real.pi) :
    zeroPeakBox D δ ⊆ coordinateFrequencyCube D := by
  have hδltPi : δ < Real.pi := by
    linarith [hδpi, Real.pi_pos]
  intro x hx i
  have hxi : |x i| ≤ δ := hx i
  refine ⟨?_, ?_⟩
  · have hxlow : -δ ≤ x i := (abs_le.mp hxi).1
    linarith
  · have hxupp : x i ≤ δ := (abs_le.mp hxi).2
    linarith

/-- The union of the zero-peak sign boxes is the open product chart
`(-δ, δ)^D` determined by the chosen half-open conventions. -/
private lemma iUnion_zeroPeakSignBox_eq_piIoo (D : ℕ) (δ : ℝ) :
    (⋃ ε : Fin D → Bool, zeroPeakSignBox D δ ε) =
      {x : Fin D → ℝ | ∀ i, x i ∈ Set.Ioo (-δ) δ} := by
  classical
  -- The `Ioc/Ico` sign charts exclude both outer endpoints in each coordinate.
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨ε, hε⟩
    -- Proof comment: a point in one sign chart lies in the open interval `(-δ, δ)` in every
    -- coordinate, regardless of the chart sign.
    intro i
    have hxi : x i ∈ zeroPeakSignInterval δ (ε i) := by
      simpa [zeroPeakSignBox, Set.mem_pi] using hε i (by simp)
    by_cases h : ε i
    · have hmem : x i ∈ Set.Ioc (-δ) 0 := by
        simpa [zeroPeakSignInterval, h] using hxi
      have hδpos : 0 < δ := by
        linarith [hmem.1, hmem.2]
      exact ⟨hmem.1, by linarith [hmem.2, hδpos]⟩
    · have hmem : x i ∈ Set.Ico 0 δ := by
        simpa [zeroPeakSignInterval, h] using hxi
      have hδpos : 0 < δ := by
        linarith [hmem.1, hmem.2]
      exact ⟨by linarith [hmem.1, hδpos], hmem.2⟩
  · intro hx
    let ε : Fin D → Bool := fun i ↦ decide (x i ≤ 0)
    -- Proof comment: choose the sign coordinatewise from the sign of `x i`, then each coordinate
    -- lands in the corresponding half-open interval.
    refine Set.mem_iUnion.2 ⟨ε, ?_⟩
    rw [zeroPeakSignBox, Set.mem_pi]
    intro i hi
    by_cases hxi0 : x i ≤ 0
    · have hε : ε i = true := by
        simp [ε, hxi0]
      have hxi : x i ∈ Set.Ioc (-δ) 0 := ⟨(hx i).1, hxi0⟩
      simpa [zeroPeakSignInterval, hε] using hxi
    · have hε : ε i = false := by
        simp [ε, hxi0]
      have hxi : x i ∈ Set.Ico 0 δ := ⟨(lt_of_not_ge hxi0).le, (hx i).2⟩
      simpa [zeroPeakSignInterval, hε] using hxi

/-- The zero-peak sign-box union agrees almost everywhere with the
closed zero-peak box. -/
private lemma iUnion_zeroPeakSignBox_ae_eq_zeroPeakBox (D : ℕ) (δ : ℝ) :
    (⋃ ε : Fin D → Bool, zeroPeakSignBox D δ ε) =ᵐ[volume] zeroPeakBox D δ := by
  -- Proof comment: rewrite both sides into product-box normal form and use the standard
  -- almost-everywhere replacement of `Ioo` by `Icc` in each coordinate.
  rw [iUnion_zeroPeakSignBox_eq_piIoo, zeroPeakBox_eq_piIcc]
  have hPi :
      {x : Fin D → ℝ | ∀ i, x i ∈ Set.Ioo (-δ) δ} =
        Set.pi Set.univ (fun i : Fin D => Set.Ioo (-δ) δ) := by
    ext x
    simp [Set.mem_ofPred_eq]
  rw [hPi, MeasureTheory.volume_pi]
  simpa using
    (Measure.univ_pi_Ioo_ae_eq_Icc
      (μ := fun _ : Fin D ↦ (volume : Measure ℝ))
      (f := fun _ : Fin D ↦ -δ) (g := fun _ : Fin D ↦ δ))

/-- The wrapped-peak sign boxes exactly partition the wrapped peak
chart. -/
private lemma iUnion_wrappedPeakSignBox_eq_wrappedPeakBox (D : ℕ) (δ : ℝ) :
    (⋃ ε : Fin D → Bool, wrappedPeakSignBox D δ ε) = wrappedPeakBox D δ := by
  classical
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨ε, hε⟩
    -- Proof comment: membership in a single wrapped sign chart gives the corresponding boundary
    -- strip alternative in every coordinate.
    intro i
    have hxi : x i ∈ wrappedPeakSignInterval δ (ε i) := by
      simpa [wrappedPeakSignBox, Set.mem_pi] using hε i (by simp)
    by_cases h : ε i
    · exact Or.inr (by simpa [wrappedPeakSignInterval, h] using hxi)
    · exact Or.inl (by simpa [wrappedPeakSignInterval, h] using hxi)
  · intro hx
    let ε : Fin D → Bool := fun i ↦ if x i ∈ Set.Ioc (Real.pi - δ) Real.pi then true else false
    -- Proof comment: choose the sign from whether the coordinate lies in the right boundary strip.
    refine Set.mem_iUnion.2 ⟨ε, ?_⟩
    rw [wrappedPeakSignBox, Set.mem_pi]
    intro i hi
    by_cases hright : x i ∈ Set.Ioc (Real.pi - δ) Real.pi
    · have hε : ε i = true := by
        unfold ε
        simp [hright]
      rw [hε, wrappedPeakSignInterval]
      exact hright
    · have hleft : x i ∈ Set.Ico (-Real.pi) (-Real.pi + δ) := by
        rcases hx i with hleft | hright'
        · exact hleft
        · exact False.elim (hright hright')
      have hε : ε i = false := by
        unfold ε
        simp [hright]
      rw [hε, wrappedPeakSignInterval]
      exact hleft

/-- The `±π` translation attached to a sign chart flips the sign of
the coordinate symbol, so its even powers are unchanged. -/
private lemma coordinateSimpleWalkSymbol_peakSignShift_evenPow
    {D n : ℕ} [NeZero D] (ε : Fin D → Bool) (x : Fin D → ℝ) :
    coordinateSimpleWalkSymbol D (peakSignShift ε + x) ^ (2 * n) =
      coordinateSimpleWalkSymbol D x ^ (2 * n) := by
  have hshift :
      coordinateSimpleWalkSymbol D (peakSignShift ε + x) = -coordinateSimpleWalkSymbol D x := by
    rw [coordinateSimpleWalkSymbol, coordinateSimpleWalkSymbol, simpleWalkSymbol, simpleWalkSymbol]
    calc
      (D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos ((peakSignShift ε + x) i)
          = (D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos ((if ε i then -Real.pi else Real.pi) + x i) := by
              simp only [peakSignShift, Pi.add_apply]
      _ = (D : ℝ)⁻¹ * ∑ i : Fin D, -(Real.cos (x i)) := by
              congr 1
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              by_cases h : ε i
              · rw [h]
                simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
                  (Real.cos_sub_pi (x i))
              · rw [ite_eq_right h]
                simpa [add_comm, add_left_comm, add_assoc] using (Real.cos_add_pi (x i))
      _ = (D : ℝ)⁻¹ * (-(∑ i : Fin D, Real.cos (x i))) := by
            have hsumneg :
                (∑ i : Fin D, -Real.cos (x i)) = -(∑ i : Fin D, Real.cos (x i)) := by
              rw [Finset.sum_neg_distrib]
            exact congrArg (fun r : ℝ ↦ (D : ℝ)⁻¹ * r) hsumneg
      _ = -((D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (x i)) := by ring
    -- Proof comment: shifting each coordinate by `±π` flips every cosine term.
  rw [hshift]
  simp

/-- Translating a wrapped sign box by its constant `±π` shift lands
exactly on the corresponding zero sign box. -/
private lemma wrappedPeakSignBox_image_eq_zeroPeakSignBox
    {D : ℕ} (δ : ℝ) (ε : Fin D → Bool) :
    (fun x : Fin D → ℝ ↦ peakSignShift ε + x) '' wrappedPeakSignBox D δ ε =
      zeroPeakSignBox D δ ε := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ∀ i : Fin D, x i ∈ wrappedPeakSignInterval δ (ε i) := by
      simpa [wrappedPeakSignBox, Set.mem_pi] using hx
    rw [zeroPeakSignBox, Set.mem_pi]
    intro i
    by_cases h : ε i
    · have hmem : x i - Real.pi ∈ Set.Ioc (-δ) 0 := by
        have hxi : x i ∈ Set.Ioc (Real.pi - δ) Real.pi := by
          simpa [wrappedPeakSignInterval, h] using hx' i
        exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      simpa [peakSignShift, zeroPeakSignInterval, h, sub_eq_add_neg, add_comm, add_left_comm,
        add_assoc] using hmem
    · have hmem : Real.pi + x i ∈ Set.Ico 0 δ := by
        have hxi : x i ∈ Set.Ico (-Real.pi) (-Real.pi + δ) := by
          simpa [wrappedPeakSignInterval, h] using hx' i
        exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
      simpa [peakSignShift, zeroPeakSignInterval, h, add_comm, add_left_comm, add_assoc] using hmem
  · intro hy
    refine ⟨fun i ↦ y i - peakSignShift ε i, ?_, ?_⟩
    · have hy' : ∀ i : Fin D, y i ∈ zeroPeakSignInterval δ (ε i) := by
        simpa [zeroPeakSignBox, Set.mem_pi] using hy
      rw [wrappedPeakSignBox, Set.mem_pi]
      intro i
      by_cases h : ε i
      · have hmem : y i + Real.pi ∈ Set.Ioc (Real.pi - δ) Real.pi := by
          have hyi : y i ∈ Set.Ioc (-δ) 0 := by
            simpa [zeroPeakSignInterval, h] using hy' i
          exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
        simpa [peakSignShift, wrappedPeakSignInterval, h, sub_eq_add_neg, add_comm, add_left_comm,
          add_assoc] using hmem
      · have hmem : y i - Real.pi ∈ Set.Ico (-Real.pi) (-Real.pi + δ) := by
          have hyi : y i ∈ Set.Ico 0 δ := by
            simpa [zeroPeakSignInterval, h] using hy' i
          exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
        simpa [peakSignShift, wrappedPeakSignInterval, h, sub_eq_add_neg, add_comm, add_left_comm,
          add_assoc] using hmem
    · ext i
      by_cases h : ε i <;> simp [peakSignShift, h]

/-- Each sign-refined wrapped peak integral transports to the
corresponding sign-refined zero peak integral. -/
private lemma wrappedPeakSignBoxIntegral_eq_zeroPeakSignBoxIntegral
    {D n : ℕ} [NeZero D] (δ : ℝ) (ε : Fin D → Bool) :
    ∫ x in wrappedPeakSignBox D δ ε, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume =
      ∫ x in zeroPeakSignBox D δ ε, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume := by
  let τ : (Fin D → ℝ) → (Fin D → ℝ) := fun x ↦ peakSignShift ε + x
  let g : (Fin D → ℝ) → ℝ := fun x ↦ coordinateSimpleWalkSymbol D x ^ (2 * n)
  have hmp : MeasurePreserving τ volume volume := by
    simpa [τ] using (measurePreserving_add_left volume (peakSignShift ε))
  have hme : MeasurableEmbedding τ := by
    simpa [τ] using (measurableEmbedding_addLeft (peakSignShift ε))
  calc
    ∫ x in wrappedPeakSignBox D δ ε, g x ∂volume
        = ∫ x in wrappedPeakSignBox D δ ε, g (τ x) ∂volume := by
            refine integral_congr_ae ?_
            filter_upwards with x
            simp [g, τ, coordinateSimpleWalkSymbol_peakSignShift_evenPow]
    _ = ∫ y in τ '' wrappedPeakSignBox D δ ε, g y ∂volume := by
          symm
          exact MeasurePreserving.setIntegral_image_emb hmp hme g (wrappedPeakSignBox D δ ε)
    _ = ∫ y in zeroPeakSignBox D δ ε, g y ∂volume := by
          rw [wrappedPeakSignBox_image_eq_zeroPeakSignBox]

/-- Every zero-peak sign box sits inside the closed frequency cube
once `δ < π`. -/
private lemma zeroPeakSignBox_subset_closedCoordinateFrequencyCube
    {D : ℕ} {δ : ℝ} (hδpi : 2 * δ < Real.pi) (ε : Fin D → Bool) :
    zeroPeakSignBox D δ ε ⊆ closedCoordinateFrequencyCube D := by
  have hδltPi : δ < Real.pi := by
    linarith [hδpi, Real.pi_pos]
  intro x hx
  -- Proof comment: each sign interval lies inside `[-π, π]` because `δ < π`.
  change (fun _ : Fin D ↦ -Real.pi) ≤ x ∧ x ≤ fun _ : Fin D ↦ Real.pi
  constructor
  · intro i
    have hxi : x i ∈ zeroPeakSignInterval δ (ε i) := by
      simpa [zeroPeakSignBox, Set.mem_pi] using hx i (by simp)
    by_cases h : ε i
    · have hmem : x i ∈ Set.Ioc (-δ) 0 := by
        simpa [zeroPeakSignInterval, h] using hxi
      linarith [hmem.1, hδltPi]
    · have hmem : x i ∈ Set.Ico 0 δ := by
        simpa [zeroPeakSignInterval, h] using hxi
      exact le_trans (by linarith [Real.pi_pos] : -Real.pi ≤ 0) hmem.1
  · intro i
    have hxi : x i ∈ zeroPeakSignInterval δ (ε i) := by
      simpa [zeroPeakSignBox, Set.mem_pi] using hx i (by simp)
    by_cases h : ε i
    · have hmem : x i ∈ Set.Ioc (-δ) 0 := by
        simpa [zeroPeakSignInterval, h] using hxi
      linarith [hmem.2, Real.pi_pos]
    · have hmem : x i ∈ Set.Ico 0 δ := by
        simpa [zeroPeakSignInterval, h] using hxi
      exact (le_of_lt hmem.2).trans (le_of_lt hδltPi)

/-- Every wrapped-peak sign box lies in the closed frequency cube. -/
private lemma wrappedPeakSignBox_subset_closedCoordinateFrequencyCube
    {D : ℕ} {δ : ℝ} (hδpi : 2 * δ < Real.pi) (ε : Fin D → Bool) :
    wrappedPeakSignBox D δ ε ⊆ closedCoordinateFrequencyCube D := by
  have hδltTwoPi : δ < 2 * Real.pi := by
    linarith [hδpi, Real.pi_pos]
  intro x hx
  -- Proof comment: the boundary-strip intervals stay in `[-π, π]` once `δ < 2π`, which follows
  -- from the standing separation hypothesis `2δ < π`.
  change (fun _ : Fin D ↦ -Real.pi) ≤ x ∧ x ≤ fun _ : Fin D ↦ Real.pi
  constructor
  · intro i
    have hxi : x i ∈ wrappedPeakSignInterval δ (ε i) := by
      simpa [wrappedPeakSignBox, Set.mem_pi] using hx i (by simp)
    by_cases h : ε i
    · have hmem : x i ∈ Set.Ioc (Real.pi - δ) Real.pi := by
        simpa [wrappedPeakSignInterval, h] using hxi
      linarith [hmem.1, hδltTwoPi]
    · have hmem : x i ∈ Set.Ico (-Real.pi) (-Real.pi + δ) := by
        simpa [wrappedPeakSignInterval, h] using hxi
      exact hmem.1
  · intro i
    have hxi : x i ∈ wrappedPeakSignInterval δ (ε i) := by
      simpa [wrappedPeakSignBox, Set.mem_pi] using hx i (by simp)
    by_cases h : ε i
    · have hmem : x i ∈ Set.Ioc (Real.pi - δ) Real.pi := by
        simpa [wrappedPeakSignInterval, h] using hxi
      exact hmem.2
    · have hmem : x i ∈ Set.Ico (-Real.pi) (-Real.pi + δ) := by
        simpa [wrappedPeakSignInterval, h] using hxi
      exact (le_of_lt hmem.2).trans <| by linarith [hδltTwoPi]

/-- The full wrapped peak integral equals the zero peak integral after
reassembling the sign-box transports. -/
private lemma wrappedPeakBoxIntegral_eq_zeroPeakBoxIntegral
    {D n : ℕ} [NeZero D] {δ : ℝ} (hδpi : 2 * δ < Real.pi) :
    ∫ x in wrappedPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume =
      ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume := by
  let f : (Fin D → ℝ) → ℝ := fun x ↦ coordinateSimpleWalkSymbol D x ^ (2 * n)
  have hWrapInt :
      ∀ ε : Fin D → Bool, IntegrableOn f (wrappedPeakSignBox D δ ε) volume := by
    intro ε
    -- Proof comment: every wrapped sign box sits in the closed cube, where the symbol is bounded.
    refine integrableOn_coordinateSimpleWalkSymbol_pow_of_subset_closedCube
      (D := D) (n := n) ?_
    exact wrappedPeakSignBox_subset_closedCoordinateFrequencyCube (hδpi := hδpi) ε
  have hZeroUnionInt :
      IntegrableOn f (⋃ ε : Fin D → Bool, zeroPeakSignBox D δ ε) volume := by
    have hδltPi : δ < Real.pi := by
      linarith [hδpi, Real.pi_pos]
    -- Proof comment: after rewriting the union to `(-δ, δ)^D`, the same bounded closed-cube
    -- integrability argument applies.
    refine integrableOn_coordinateSimpleWalkSymbol_pow_of_subset_closedCube
      (D := D) (n := n) ?_
    rw [iUnion_zeroPeakSignBox_eq_piIoo]
    intro x hx
    change (fun _ : Fin D ↦ -Real.pi) ≤ x ∧ x ≤ fun _ : Fin D ↦ Real.pi
    constructor <;> intro i
    · have hxi : x i ∈ Set.Ioo (-δ) δ := hx i
      linarith [hxi.1, hδltPi]
    · have hxi : x i ∈ Set.Ioo (-δ) δ := hx i
      linarith [hxi.2, hδltPi]
  have hWrappedUnion :
      ∫ x in wrappedPeakBox D δ, f x ∂volume =
        ∑ ε : Fin D → Bool, ∫ x in wrappedPeakSignBox D δ ε, f x ∂volume := by
    -- Proof comment: the wrapped sign charts form an exact finite disjoint partition.
    rw [← iUnion_wrappedPeakSignBox_eq_wrappedPeakBox]
    simpa [f] using
      (MeasureTheory.integral_iUnion_fintype
        (f := f) (μ := volume) (s := fun ε : Fin D → Bool ↦ wrappedPeakSignBox D δ ε)
        (hs := fun ε ↦ measurableSet_wrappedPeakSignBox D δ ε)
        (h's := wrappedPeakSignBox_pairwiseDisjoint D δ hδpi)
        (hf := hWrapInt))
  have hZeroUnion :
      ∫ x in ⋃ ε : Fin D → Bool, zeroPeakSignBox D δ ε, f x ∂volume =
        ∑ ε : Fin D → Bool, ∫ x in zeroPeakSignBox D δ ε, f x ∂volume := by
    -- Proof comment: on the zero side the sign charts are only pairwise `AEDisjoint`, so the
    -- countable-union theorem is the right reassembly tool.
    calc
      ∫ x in ⋃ ε : Fin D → Bool, zeroPeakSignBox D δ ε, f x ∂volume
          = ∑' ε : Fin D → Bool, ∫ x in zeroPeakSignBox D δ ε, f x ∂volume := by
              exact MeasureTheory.integral_iUnion_ae
                (f := f) (μ := volume) (s := fun ε : Fin D → Bool ↦ zeroPeakSignBox D δ ε)
                (hm := fun ε ↦ (measurableSet_zeroPeakSignBox D δ ε).nullMeasurableSet)
                (hd := zeroPeakSignBox_pairwiseAEDisjoint D δ)
                (hfi := hZeroUnionInt)
      _ = ∑ ε : Fin D → Bool, ∫ x in zeroPeakSignBox D δ ε, f x ∂volume := by
            exact
              (tsum_fintype
                (fun ε : Fin D → Bool ↦ ∫ x in zeroPeakSignBox D δ ε, f x ∂volume))
  have hTransportSum :
      (∑ ε : Fin D → Bool, ∫ x in wrappedPeakSignBox D δ ε, f x ∂volume) =
        ∑ ε : Fin D → Bool, ∫ x in zeroPeakSignBox D δ ε, f x ∂volume := by
    -- Proof comment: each wrapped chart transports to its zero chart by the constant `±π`
    -- translation.
    refine Finset.sum_congr rfl ?_
    intro ε hε
    exact wrappedPeakSignBoxIntegral_eq_zeroPeakSignBoxIntegral (D := D) (n := n) δ ε
  calc
    ∫ x in wrappedPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume
        = ∑ ε : Fin D → Bool, ∫ x in wrappedPeakSignBox D δ ε, f x ∂volume := by
            simpa [f] using hWrappedUnion
    _ = ∑ ε : Fin D → Bool, ∫ x in zeroPeakSignBox D δ ε, f x ∂volume := hTransportSum
    _ = ∫ x in ⋃ ε : Fin D → Bool, zeroPeakSignBox D δ ε, f x ∂volume := by
          symm
          exact hZeroUnion
    _ = ∫ x in zeroPeakBox D δ, f x ∂volume := by
          exact MeasureTheory.setIntegral_congr_set
            (μ := volume) (f := f) (iUnion_zeroPeakSignBox_ae_eq_zeroPeakBox D δ)
    _ = ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume := by
          rfl

/-- Inside the wrapped peak, the only points missing from the
half-open coordinate cube are the coordinate hyperplanes `x i = π`, which have zero volume. -/
private lemma wrappedPeakBox_ae_eq_wrappedPeakBox_inter_coordinateFrequencyCube
    {D : ℕ} {δ : ℝ} (hδpi : 2 * δ < Real.pi) :
    (wrappedPeakBox D δ : Set (Fin D → ℝ)) =ᵐ[(volume : Measure (Fin D → ℝ))]
      ((wrappedPeakBox D δ ∩ coordinateFrequencyCube D) : Set (Fin D → ℝ)) := by
  let bad : Set (Fin D → ℝ) := ⋃ i : Fin D, Function.eval i ⁻¹' ({Real.pi} : Set ℝ)
  have hbad_zero : volume bad = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    simpa [MeasureTheory.volume_pi] using
      (Measure.pi_eval_preimage_null (μ := fun _ : Fin D ↦ (volume : Measure ℝ)) (i := i)
        (s := ({Real.pi} : Set ℝ)) (by simp))
  have hδltTwoPi : δ < 2 * Real.pi := by
    linarith [hδpi, Real.pi_pos]
  filter_upwards [compl_mem_ae_iff.2 hbad_zero] with x hxbad
  apply propext
  constructor
  · intro hxWrap
    refine ⟨hxWrap, ?_⟩
    intro i
    rcases hxWrap i with hleft | hright
    · refine ⟨hleft.1, ?_⟩
      linarith [hleft.2, hδpi, Real.pi_pos]
    · have hne : x i ≠ Real.pi := by
        intro hEq
        apply hxbad
        refine Set.mem_iUnion.2 ⟨i, ?_⟩
        simp [hEq]
      refine ⟨?_, lt_of_le_of_ne hright.2 hne⟩
      linarith [hright.1, hδltTwoPi]
  · intro hx
    exact hx.1

/-- When the two peaks are separated, the zero peak and the wrapped
peak are disjoint. -/
private lemma zeroPeakBox_disjoint_wrappedPeakBox
    {D : ℕ} [NeZero D] {δ : ℝ} (hδpi : 2 * δ < Real.pi) :
    Disjoint (zeroPeakBox D δ) (wrappedPeakBox D δ) := by
  rw [Set.disjoint_left]
  intro x hxZero hxWrap
  let i : Fin D := ⟨0, Nat.pos_of_ne_zero (NeZero.ne D)⟩
  have hAbs : |x i| ≤ δ := hxZero i
  rcases hxWrap i with hleft | hright
  · have hxlow : -δ ≤ x i := (abs_le.mp hAbs).1
    linarith [hxlow, hleft.2]
  · have hxupp : x i ≤ δ := (abs_le.mp hAbs).2
    linarith [hxupp, hright.1]

/-- The coordinate cube has the same volume as the Euclidean
frequency cube `[-π, π)^D`. -/
private lemma volume_coordinateFrequencyCube
    (D : ℕ) :
    volume (coordinateFrequencyCube D) = ENNReal.ofReal ((2 * Real.pi : ℝ) ^ D) := by
  -- Proof comment: transport the coordinate cube through the volume-preserving `WithLp.toLp`
  -- equivalence and reuse the Euclidean cube volume formula.
  calc
    volume (coordinateFrequencyCube D)
      = volume ((WithLp.toLp 2) ⁻¹' latticeFrequencyCube D) := by
          simp [coordinateFrequencyCube, latticeFrequencyCube]
    _ = volume (latticeFrequencyCube D) := by
          rw [(PiLp.volume_preserving_toLp (ι := Fin D)).measure_preimage
            (s := latticeFrequencyCube D) (measurableSet_latticeFrequencyCube D).nullMeasurableSet]
    _ = ENNReal.ofReal ((2 * Real.pi : ℝ) ^ D) := by
          simpa using volume_latticeFrequencyCube D

/-- Points in the wrapped remainder have at least one coordinate
outside the zero peak box. -/
private lemma exists_abs_gt_of_mem_wrappedRemainder
    {D : ℕ} {δ : ℝ} {x : Fin D → ℝ}
    (hx : x ∈ wrappedRemainderBox D δ) :
    ∃ i : Fin D, δ < |x i| := by
  classical
  have hxZero : x ∉ zeroPeakBox D δ := by
    exact fun hx0 ↦ hx.2 (Or.inl hx0)
  -- Proof comment: failure of zero-box membership means that some coordinate exceeds the
  -- threshold `δ` in absolute value.
  have hxZero' : ¬ ∀ i, |x i| ≤ δ := by
    simpa [zeroPeakBox] using hxZero
  rw [not_forall] at hxZero'
  rcases hxZero' with ⟨i, hi⟩
  exact ⟨i, lt_of_not_ge hi⟩

/-- Points in the wrapped remainder also have a coordinate staying
away from the wrapped `±π` boundary strips. -/
private lemma exists_mem_centeredStrip_of_mem_wrappedRemainder
    {D : ℕ} {δ : ℝ} {x : Fin D → ℝ}
    (hx : x ∈ wrappedRemainderBox D δ) :
    ∃ i : Fin D, -Real.pi + δ ≤ x i ∧ x i ≤ Real.pi - δ := by
  classical
  have hxWrap :
      ¬ ∀ i, x i ∈ Set.Ico (-Real.pi) (-Real.pi + δ) ∨ x i ∈ Set.Ioc (Real.pi - δ) Real.pi := by
    simpa [wrappedPeakBox] using (fun hx0 ↦ hx.2 (Or.inr hx0) : x ∈ wrappedPeakBox D δ → False)
  push Not at hxWrap
  rcases hxWrap with ⟨i, hi⟩
  have hCube : x i ∈ Set.Ico (-Real.pi) Real.pi := hx.1 i
  have hnotLeft : x i ∉ Set.Ico (-Real.pi) (-Real.pi + δ) := by
    exact hi.1
  have hnotRight : x i ∉ Set.Ioc (Real.pi - δ) Real.pi := by
    exact hi.2
  have hlowCube : -Real.pi ≤ x i := hCube.1
  have huppCube : x i < Real.pi := hCube.2
  have hlow : -Real.pi + δ ≤ x i := by
    by_contra hlow
    exact hnotLeft ⟨hlowCube, lt_of_not_ge hlow⟩
  have hupp : x i ≤ Real.pi - δ := by
    by_contra hupp
    exact hnotRight ⟨lt_of_not_ge hupp, huppCube.le⟩
  -- Proof comment: one coordinate avoids both boundary strips, so it lies in the centered strip
  -- `[−π + δ, π − δ]`.
  exact ⟨i, hlow, hupp⟩

/-- On the wrapped remainder, the coordinate simple-walk symbol is
uniformly bounded by some explicit `ρ < 1`. -/
private lemma coordinateSimpleWalkSymbol_abs_le_rho_of_mem_wrappedRemainder
    {D : ℕ} [NeZero D] {δ : ℝ}
    (hδ : 0 < δ) (hδpi : 2 * δ < Real.pi) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ x ∈ wrappedRemainderBox D δ, |coordinateSimpleWalkSymbol D x| ≤ ρ := by
  let ρ : ℝ := ((((D - 1 : ℕ) : ℝ) + Real.cos δ) / (D : ℝ))
  have hD0 : (D : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne D)
  have hDposNat : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hDpos : 0 < (D : ℝ) := by
    exact_mod_cast hDposNat
  have hδltPiDivTwo : δ < Real.pi / 2 := by
    linarith [hδpi]
  have hcosPos : 0 < Real.cos δ := by
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, hδltPiDivTwo⟩
  have hcosNe : Real.cos δ ≠ 1 := by
    intro hcos
    have hltTwoPi : δ < 2 * Real.pi := by
      linarith [hδpi, Real.pi_pos]
    have hδzero : δ = 0 := by
      exact (Real.cos_eq_one_iff_of_lt_of_lt (x := δ) (by linarith [Real.pi_pos]) hltTwoPi).1 hcos
    exact hδ.ne' hδzero
  have hcosLtOne : Real.cos δ < 1 := by
    exact lt_of_le_of_ne (Real.cos_le_one δ) hcosNe
  have hcastPred : (((D - 1 : ℕ) : ℝ)) = (D : ℝ) - 1 := by
    have hcastPredNat : D - 1 + 1 = D := Nat.sub_add_cancel (Nat.succ_le_of_lt hDposNat)
    have hcastPredReal : (((D - 1 : ℕ) : ℝ) + 1) = (D : ℝ) := by
      exact_mod_cast hcastPredNat
    linarith
  have hρpos : 0 < ρ := by
    -- Proof comment: the explicit numerator is positive because `cos δ > 0`.
    have hnumPos : 0 < (((D - 1 : ℕ) : ℝ) + Real.cos δ) := by
      positivity
    exact div_pos hnumPos hDpos
  have hρlt : ρ < 1 := by
    -- Proof comment: the numerator is strictly smaller than `D` because the exceptional
    -- coordinate contributes at most `cos δ < 1`.
    have hnumLt : (((D - 1 : ℕ) : ℝ) + Real.cos δ) < (D : ℝ) := by
      rw [hcastPred]
      linarith
    exact (div_lt_one hDpos).2 hnumLt
  refine ⟨ρ, hρpos, hρlt, ?_⟩
  intro x hx
  rcases exists_abs_gt_of_mem_wrappedRemainder hx with ⟨i, hi⟩
  rcases exists_mem_centeredStrip_of_mem_wrappedRemainder hx with ⟨j, hjlow, hjupp⟩
  have habsi : δ ≤ |x i| := hi.le
  have hcosUpper : Real.cos (x i) ≤ Real.cos δ := by
    have habsi_le_pi : |x i| ≤ Real.pi := by
      have hCube : x i ∈ Set.Ico (-Real.pi) Real.pi := hx.1 i
      rw [abs_le]
      constructor <;> linarith [hCube.1, hCube.2]
    have := Real.cos_le_cos_of_nonneg_of_le_pi hδ.le habsi_le_pi habsi
    simpa [Real.cos_abs] using this
  have hcosLower : -Real.cos δ ≤ Real.cos (x j) := by
    have habsj : |x j| ≤ Real.pi - δ := by
      rw [abs_le]
      constructor <;> linarith
    have hpiSub : Real.pi - δ ≤ Real.pi := by
      linarith
    have hcosAbs :
        Real.cos (Real.pi - δ) ≤ Real.cos |x j| := by
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hpiSub habsj
    simpa [Real.cos_abs, Real.cos_pi_sub] using hcosAbs
  have hsumUpper :
      ∑ k : Fin D, Real.cos (x k) ≤ (((D - 1 : ℕ) : ℝ) + Real.cos δ) := by
    -- Proof comment: one coordinate is bounded by `cos δ`, while every other coordinate is at
    -- most `1`.
    have hspliti :
        ∑ k : Fin D, Real.cos (x k) =
          Real.cos (x i) +
            Finset.sum (Finset.univ.erase i) (fun k : Fin D ↦ Real.cos (x k)) := by
      exact (Finset.add_sum_erase Finset.univ
        (fun k : Fin D ↦ Real.cos (x k)) (Finset.mem_univ i)).symm
    calc
      ∑ k : Fin D, Real.cos (x k)
          = Real.cos (x i) +
              Finset.sum (Finset.univ.erase i) (fun k : Fin D ↦ Real.cos (x k)) := hspliti
      _ ≤ Real.cos δ + Finset.sum (Finset.univ.erase i) (fun k : Fin D ↦ Real.cos (x k)) := by
            exact add_le_add hcosUpper le_rfl
      _ ≤ Real.cos δ + Finset.sum (Finset.univ.erase i) (fun _ : Fin D ↦ (1 : ℝ)) := by
            exact add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ Real.cos_le_one (x k))
      _ = (((D - 1 : ℕ) : ℝ) + Real.cos δ) := by
            simp [add_comm]
  have hsumLower :
      -((((D - 1 : ℕ) : ℝ) + Real.cos δ)) ≤ ∑ k : Fin D, Real.cos (x k) := by
    -- Proof comment: one coordinate is bounded below by `-cos δ`, while every other coordinate is
    -- at least `-1`.
    have hsplitj :
        ∑ k : Fin D, Real.cos (x k) =
          Real.cos (x j) +
            Finset.sum (Finset.univ.erase j) (fun k : Fin D ↦ Real.cos (x k)) := by
      exact (Finset.add_sum_erase Finset.univ
        (fun k : Fin D ↦ Real.cos (x k)) (Finset.mem_univ j)).symm
    calc
      -((((D - 1 : ℕ) : ℝ) + Real.cos δ))
          = (-Real.cos δ) + Finset.sum (Finset.univ.erase j) (fun _ : Fin D ↦ (-1 : ℝ)) := by
              simp [add_comm]
      _ ≤ Real.cos (x j) + Finset.sum (Finset.univ.erase j) (fun _ : Fin D ↦ (-1 : ℝ)) := by
            exact add_le_add hcosLower le_rfl
      _ ≤ Real.cos (x j) +
            Finset.sum (Finset.univ.erase j) (fun k : Fin D ↦ Real.cos (x k)) := by
            exact add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ Real.neg_one_le_cos (x k))
      _ = ∑ k : Fin D, Real.cos (x k) := by
            rw [hsplitj]
  have hupperAvg : coordinateSimpleWalkSymbol D x ≤ ρ := by
    -- Proof comment: divide the upper sum estimate by the positive dimension factor `D`.
    have hInvNonneg : 0 ≤ (D : ℝ)⁻¹ := by positivity
    have hmul :
        (D : ℝ)⁻¹ * (∑ k : Fin D, Real.cos (x k))
          ≤ (D : ℝ)⁻¹ * ((((D - 1 : ℕ) : ℝ) + Real.cos δ)) :=
      mul_le_mul_of_nonneg_left hsumUpper hInvNonneg
    simpa [coordinateSimpleWalkSymbol, simpleWalkSymbol, ρ, div_eq_mul_inv,
      mul_comm, mul_left_comm, mul_assoc] using hmul
  have hlowerAvg : -ρ ≤ coordinateSimpleWalkSymbol D x := by
    -- Proof comment: divide the lower sum estimate by the same positive factor.
    have hInvNonneg : 0 ≤ (D : ℝ)⁻¹ := by positivity
    have hmul :
        (D : ℝ)⁻¹ * (-((((D - 1 : ℕ) : ℝ) + Real.cos δ)))
          ≤ (D : ℝ)⁻¹ * (∑ k : Fin D, Real.cos (x k)) :=
      mul_le_mul_of_nonneg_left hsumLower hInvNonneg
    simpa [coordinateSimpleWalkSymbol, simpleWalkSymbol, ρ, div_eq_mul_inv,
      mul_add, mul_comm, mul_left_comm, mul_assoc] using hmul
  exact abs_le.mpr ⟨hlowerAvg, hupperAvg⟩

/-- On the coordinate cube, the `2n`-th power of the symbol splits
into integrals over the two peak charts and over their complement in the half-open cube. -/
private lemma simpleWalkSymbol_wrappedBoundarySplit
    {D : ℕ} [NeZero D] {δ : ℝ}
    (hδpi : 2 * δ < Real.pi) (n : ℕ) :
    ∫ x in coordinateFrequencyCube D, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume =
      2 * ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume +
        ∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume := by
  let f : (Fin D → ℝ) → ℝ := fun x ↦ coordinateSimpleWalkSymbol D x ^ (2 * n)
  let splitSet : Set (Fin D → ℝ) :=
    zeroPeakBox D δ ∪ ((wrappedPeakBox D δ ∩ coordinateFrequencyCube D) ∪ wrappedRemainderBox D δ)
  have hZeroMeas : MeasurableSet (zeroPeakBox D δ) := by
    rw [zeroPeakBox_eq_piIcc]
    exact measurableSet_Icc
  have hCubeMeas : MeasurableSet (coordinateFrequencyCube D) :=
    measurableSet_coordinateFrequencyCube D
  have hWrappedMeas : MeasurableSet (wrappedPeakBox D δ) :=
    measurableSet_wrappedPeakBox D δ
  have hWrappedCubeMeas : MeasurableSet (wrappedPeakBox D δ ∩ coordinateFrequencyCube D) :=
    hWrappedMeas.inter hCubeMeas
  have hRemainderMeas : MeasurableSet (wrappedRemainderBox D δ) := by
    simpa [wrappedRemainderBox] using hCubeMeas.diff (hZeroMeas.union hWrappedMeas)
  have hZeroSubsetCube : zeroPeakBox D δ ⊆ coordinateFrequencyCube D :=
    zeroPeakBox_subset_coordinateFrequencyCube (hδpi := hδpi)
  have hZeroInt : IntegrableOn f (zeroPeakBox D δ) volume := by
    refine integrableOn_coordinateSimpleWalkSymbol_pow_of_subset_closedCube
      (D := D) (n := n) ?_
    exact Set.Subset.trans hZeroSubsetCube
      (coordinateFrequencyCube_subset_closedCoordinateFrequencyCube D)
  have hWrappedCubeInt :
      IntegrableOn f (wrappedPeakBox D δ ∩ coordinateFrequencyCube D) volume := by
    refine integrableOn_coordinateSimpleWalkSymbol_pow_of_subset_closedCube
      (D := D) (n := n) ?_
    intro x hx
    exact coordinateFrequencyCube_subset_closedCoordinateFrequencyCube D hx.2
  have hRemainderInt : IntegrableOn f (wrappedRemainderBox D δ) volume := by
    refine integrableOn_coordinateSimpleWalkSymbol_pow_of_subset_closedCube
      (D := D) (n := n) ?_
    intro x hx
    exact coordinateFrequencyCube_subset_closedCoordinateFrequencyCube D hx.1
  have hRestInt :
      IntegrableOn f ((wrappedPeakBox D δ ∩ coordinateFrequencyCube D) ∪ wrappedRemainderBox D δ)
        volume := by
    refine integrableOn_coordinateSimpleWalkSymbol_pow_of_subset_closedCube
      (D := D) (n := n) ?_
    intro x hx
    rcases hx with hxWrap | hxRem
    · exact coordinateFrequencyCube_subset_closedCoordinateFrequencyCube D hxWrap.2
    · exact coordinateFrequencyCube_subset_closedCoordinateFrequencyCube D hxRem.1
  have hZeroWrap :
      Disjoint (zeroPeakBox D δ) (wrappedPeakBox D δ ∩ coordinateFrequencyCube D) :=
    (zeroPeakBox_disjoint_wrappedPeakBox (D := D) (hδpi := hδpi)).mono_right
      (by intro x hx; exact hx.1)
  have hZeroRemainder : Disjoint (zeroPeakBox D δ) (wrappedRemainderBox D δ) := by
    rw [Set.disjoint_left]
    intro x hxZero hxRem
    exact hxRem.2 (Or.inl hxZero)
  have hWrapRemainder : Disjoint (wrappedPeakBox D δ ∩ coordinateFrequencyCube D)
      (wrappedRemainderBox D δ) := by
    rw [Set.disjoint_left]
    intro x hxWrap hxRem
    exact hxRem.2 (Or.inr hxWrap.1)
  have hZeroRest :
      Disjoint (zeroPeakBox D δ)
        ((wrappedPeakBox D δ ∩ coordinateFrequencyCube D) ∪ wrappedRemainderBox D δ) := by
    have hZeroWrap' : ∀ ⦃x : Fin D → ℝ⦄,
        x ∈ zeroPeakBox D δ →
          x ∈ wrappedPeakBox D δ ∩ coordinateFrequencyCube D → False := by
      rw [Set.disjoint_left] at hZeroWrap
      exact hZeroWrap
    have hZeroRemainder' : ∀ ⦃x : Fin D → ℝ⦄,
        x ∈ zeroPeakBox D δ → x ∈ wrappedRemainderBox D δ → False := by
      rw [Set.disjoint_left] at hZeroRemainder
      exact hZeroRemainder
    rw [Set.disjoint_left]
    intro x hxZero hxRest
    rcases hxRest with hxWrap | hxRem
    · exact hZeroWrap' hxZero hxWrap
    · exact hZeroRemainder' hxZero hxRem
  have hPartition :
      coordinateFrequencyCube D = splitSet := by
    ext x
    constructor
    · intro hxCube
      by_cases hxZero : x ∈ zeroPeakBox D δ
      · exact Or.inl hxZero
      · by_cases hxWrap : x ∈ wrappedPeakBox D δ
        · exact Or.inr (Or.inl ⟨hxWrap, hxCube⟩)
        · exact Or.inr (Or.inr ⟨hxCube, by simp [hxZero, hxWrap]⟩)
    · intro hx
      rcases hx with hxZero | hxRest
      · exact hZeroSubsetCube hxZero
      · rcases hxRest with hxWrap | hxRem
        · exact hxWrap.2
        · exact hxRem.1
  have hWrappedCubeIntegral :
      ∫ x in wrappedPeakBox D δ ∩ coordinateFrequencyCube D, f x ∂volume =
        ∫ x in wrappedPeakBox D δ, f x ∂volume := by
    exact MeasureTheory.setIntegral_congr_set
      (μ := volume) (f := f)
      (wrappedPeakBox_ae_eq_wrappedPeakBox_inter_coordinateFrequencyCube
        (D := D) (δ := δ) hδpi).symm
  have hWrappedToZero :
      ∫ x in wrappedPeakBox D δ, f x ∂volume =
        ∫ x in zeroPeakBox D δ, f x ∂volume := by
    simpa [f] using
      (wrappedPeakBoxIntegral_eq_zeroPeakBoxIntegral
        (D := D) (n := n) (δ := δ) hδpi)
  have hCubeToPartition :
      ∫ x in coordinateFrequencyCube D, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume =
        ∫ x in splitSet, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume := by
    rw [hPartition]
  calc
    ∫ x in coordinateFrequencyCube D, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume
        = ∫ x in splitSet, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume := hCubeToPartition
    _ = ∫ x in splitSet, f x ∂volume := by
          rfl
    _ = ∫ x in zeroPeakBox D δ, f x ∂volume +
          ∫ x in ((wrappedPeakBox D δ ∩ coordinateFrequencyCube D) ∪ wrappedRemainderBox D δ),
            f x ∂volume := by
          dsimp [splitSet]
          exact MeasureTheory.setIntegral_union hZeroRest (hWrappedCubeMeas.union hRemainderMeas)
            hZeroInt
            hRestInt
    _ = ∫ x in zeroPeakBox D δ, f x ∂volume +
          (∫ x in wrappedPeakBox D δ ∩ coordinateFrequencyCube D, f x ∂volume +
            ∫ x in wrappedRemainderBox D δ, f x ∂volume) := by
            congr 1
            exact MeasureTheory.setIntegral_union hWrapRemainder hRemainderMeas
              hWrappedCubeInt
              hRemainderInt
    _ = ∫ x in zeroPeakBox D δ, f x ∂volume +
          (∫ x in zeroPeakBox D δ, f x ∂volume +
            ∫ x in wrappedRemainderBox D δ, f x ∂volume) := by
            rw [hWrappedCubeIntegral, hWrappedToZero]
    _ = 2 * ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume +
          ∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume := by
            simp [f]
            ring

/-- After scaling by `n^(D/2)`, the wrapped remainder contribution
vanishes because the symbol is uniformly strictly smaller than `1` there. -/
private lemma simpleWalkSymbol_wrappedRemainder_tendsto_zero
    {D : ℕ} [NeZero D] {δ : ℝ}
    (hδ : 0 < δ) (hδpi : 2 * δ < Real.pi) :
    Tendsto
      (fun n : Nat =>
        (n : ℝ) ^ ((D : ℝ) / 2) *
          (((2 * Real.pi) ^ D)⁻¹ *
            ∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume))
      atTop
      (nhds 0) := by
  rcases coordinateSimpleWalkSymbol_abs_le_rho_of_mem_wrappedRemainder
      (D := D) hδ hδpi with
    ⟨ρ, hρpos, hρlt, hρbound⟩
  have hCubeVol : volume (coordinateFrequencyCube D) = ENNReal.ofReal ((2 * Real.pi : ℝ) ^ D) := by
    -- Proof comment: the coordinate cube volume is the same `(2π)^D` normalization constant as
    -- in the Euclidean Fourier formula.
    simpa using volume_coordinateFrequencyCube D
  have hCubeFinite : volume (coordinateFrequencyCube D) < ⊤ := by
    rw [hCubeVol]
    exact ENNReal.ofReal_lt_top
  have hRemainderFinite : volume (wrappedRemainderBox D δ) < ⊤ := by
    -- Proof comment: the remainder sits inside the frequency cube, so it inherits finite volume.
    exact lt_of_le_of_lt (measure_mono fun _ hx ↦ hx.1) hCubeFinite
  have hCubeReal : volume.real (coordinateFrequencyCube D) = (2 * Real.pi : ℝ) ^ D := by
    rw [Measure.real, hCubeVol]
    rw [ENNReal.toReal_ofReal]
    positivity
  have hDecay :
      Tendsto (fun n : ℕ => (n : ℝ) ^ ((D : ℝ) / 2) * (ρ ^ 2) ^ n) atTop (nhds 0) := by
    let b : ℝ := -Real.log (ρ ^ 2)
    have hb : 0 < b := by
      have hρsqPos : 0 < ρ ^ 2 := by positivity
      have hρsqLt : ρ ^ 2 < 1 := by nlinarith
      have hlogNeg : Real.log (ρ ^ 2) < 0 := Real.log_neg hρsqPos hρsqLt
      simpa [b] using neg_pos.mpr hlogNeg
    have hExp :=
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((D : ℝ) / 2) b hb).comp
        tendsto_natCast_atTop_atTop
    refine hExp.congr' ?_
    filter_upwards with n
    calc
      (n : ℝ) ^ ((D : ℝ) / 2) * Real.exp (-b * (n : ℝ))
          = (n : ℝ) ^ ((D : ℝ) / 2) * (ρ ^ 2) ^ n := by
              congr 1
              calc
                Real.exp (-b * (n : ℝ))
                    = Real.exp ((n : ℝ) * Real.log (ρ ^ 2)) := by
                        congr 1
                        ring
                _ = Real.exp (Real.log (ρ ^ 2) * (n : ℝ)) := by rw [mul_comm]
                _ = (ρ ^ 2) ^ (n : ℝ) := by
                      rw [Real.rpow_def_of_pos (by positivity)]
                _ = (ρ ^ 2) ^ n := by
                      rw [Real.rpow_natCast]
      _ = (n : ℝ) ^ ((D : ℝ) / 2) * (ρ ^ 2) ^ n := by rfl
  refine squeeze_zero_norm ?_ hDecay
  intro n
  have hNormBound :
      ‖∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume‖
        ≤ (ρ ^ (2 * n)) * volume.real (wrappedRemainderBox D δ) := by
    -- Proof comment: the explicit `ρ < 1` estimate bounds the restricted integral by a constant
    -- times the real volume of the remainder box.
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const hRemainderFinite ?_
    intro x hx
    calc
      ‖coordinateSimpleWalkSymbol D x ^ (2 * n)‖
          = |coordinateSimpleWalkSymbol D x| ^ (2 * n) := by
              simp [Real.norm_eq_abs]
      _ ≤ ρ ^ (2 * n) := by
            exact pow_le_pow_left₀ (abs_nonneg _) (hρbound x hx) _
  have hNormalized :
      ‖((2 * Real.pi) ^ D)⁻¹ *
          ∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume‖
        ≤ ρ ^ (2 * n) := by
    have hConstNonneg : 0 ≤ ((2 * Real.pi : ℝ) ^ D)⁻¹ := by positivity
    have hMeasureMono :
        volume.real (wrappedRemainderBox D δ) ≤ volume.real (coordinateFrequencyCube D) := by
      exact measureReal_mono (fun _ hx ↦ hx.1) hCubeFinite.ne
    calc
      ‖((2 * Real.pi) ^ D)⁻¹ *
          ∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume‖
          = ((2 * Real.pi : ℝ) ^ D)⁻¹ *
              ‖∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n)
                ∂volume‖ := by
                  rw [norm_mul, Real.norm_of_nonneg hConstNonneg]
      _ ≤ ((2 * Real.pi : ℝ) ^ D)⁻¹ *
            ((ρ ^ (2 * n)) * volume.real (wrappedRemainderBox D δ)) := by
            gcongr
      _ ≤ ((2 * Real.pi : ℝ) ^ D)⁻¹ *
            ((ρ ^ (2 * n)) * volume.real (coordinateFrequencyCube D)) := by
            gcongr
      _ = ρ ^ (2 * n) := by
            rw [hCubeReal]
            field_simp [show ((2 * Real.pi : ℝ) ^ D) ≠ 0 by positivity]
  have hNonneg : 0 ≤ (n : ℝ) ^ ((D : ℝ) / 2) := by
    exact Real.rpow_nonneg (Nat.cast_nonneg n) _
  calc
    ‖(n : ℝ) ^ ((D : ℝ) / 2) *
        (((2 * Real.pi) ^ D)⁻¹ *
          ∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume)‖
      = (n : ℝ) ^ ((D : ℝ) / 2) *
          ‖((2 * Real.pi) ^ D)⁻¹ *
            ∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume‖ := by
              rw [norm_mul, Real.norm_of_nonneg hNonneg]
    _ ≤ (n : ℝ) ^ ((D : ℝ) / 2) * (ρ ^ (2 * n)) := by
          gcongr
    _ = (n : ℝ) ^ ((D : ℝ) / 2) * (ρ ^ 2) ^ n := by
          rw [pow_mul]

/-- The rescaled zero-peak integrand on the whole coordinate space. -/
private def rescaledZeroPeakIntegrand (D n : ℕ) (δ : ℝ) (u : Fin D → ℝ) : ℝ :=
  Set.indicator ((Real.sqrt n) • zeroPeakBox D δ)
    (fun v ↦ coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • v) ^ (2 * n)) u

/-- The zero-peak box is measurable. -/
private lemma measurableSet_zeroPeakBox (D : ℕ) (δ : ℝ) :
    MeasurableSet (zeroPeakBox D δ) := by
  -- Proof comment: the zero-peak box is the finite coordinate cube `[-δ, δ]^D`.
  rw [zeroPeakBox_eq_piIcc]
  exact measurableSet_Icc

/-- The rescaling `u = √n • x` rewrites the small-box contribution as
an integral of the rescaled indicator integrand. -/
private lemma zeroPeakScaledIndicatorIntegral_eq
    {D n : ℕ} [NeZero D] {δ : ℝ} (hn : 1 ≤ n) :
    (n : ℝ) ^ ((D : ℝ) / 2) *
        (((2 * Real.pi) ^ D)⁻¹ *
          ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume) =
      ((2 * Real.pi) ^ D)⁻¹ *
        ∫ u, rescaledZeroPeakIntegrand D n δ u ∂volume := by
  have hsqrt_pos : 0 < Real.sqrt n := by
    exact Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.mp hn))
  have hsqrt_nonneg : 0 ≤ Real.sqrt n := hsqrt_pos.le
  have hsqrt_ne : (Real.sqrt n : ℝ) ≠ 0 := hsqrt_pos.ne'
  let f : (Fin D → ℝ) → ℝ :=
    fun x ↦ coordinateSimpleWalkSymbol D x ^ (2 * n)
  let g : (Fin D → ℝ) → ℝ := fun u ↦ f ((Real.sqrt n)⁻¹ • u)
  have hset0 :
      ∫ x in zeroPeakBox D δ, f x ∂volume =
        ((Real.sqrt n) ^ D)⁻¹ *
          ∫ u in (Real.sqrt n) • zeroPeakBox D δ, f ((Real.sqrt n)⁻¹ • u) ∂volume := by
    -- Proof comment: apply the set-integral scaling formula to the rescaled integrand `g`.
    simpa [f, g, hsqrt_ne, smul_smul] using
      (Measure.setIntegral_comp_smul_of_pos
        (μ := (volume : Measure (Fin D → ℝ)))
        (f := g) (s := zeroPeakBox D δ) (hR := hsqrt_pos))
  have hset :
      ∫ u in (Real.sqrt n) • zeroPeakBox D δ, f ((Real.sqrt n)⁻¹ • u) ∂volume =
        (Real.sqrt n) ^ D * ∫ x in zeroPeakBox D δ, f x ∂volume := by
    have hc : ((Real.sqrt n) ^ D : ℝ) ≠ 0 := by positivity
    calc
      ∫ u in (Real.sqrt n) • zeroPeakBox D δ, f ((Real.sqrt n)⁻¹ • u) ∂volume
          = (Real.sqrt n) ^ D *
              (((Real.sqrt n) ^ D)⁻¹ *
                ∫ u in (Real.sqrt n) • zeroPeakBox D δ, f ((Real.sqrt n)⁻¹ • u) ∂volume) := by
                  field_simp [hc]
      _ = (Real.sqrt n) ^ D * ∫ x in zeroPeakBox D δ, f x ∂volume := by
            rw [← hset0]
  have hpow :
      (Real.sqrt n) ^ D = (n : ℝ) ^ ((D : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    calc
      (Real.sqrt n) ^ (D : ℝ)
          = (Real.sqrt n) ^ ((2 : ℝ) * ((D : ℝ) / 2)) := by
              congr 2
              ring
      _ = ((Real.sqrt n) ^ (2 : ℕ)) ^ ((D : ℝ) / 2) := by
            simpa using (Real.rpow_natCast_mul hsqrt_nonneg 2 ((D : ℝ) / 2))
      _ = (n : ℝ) ^ ((D : ℝ) / 2) := by
            simp [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hindicator :
      ∫ u, rescaledZeroPeakIntegrand D n δ u ∂volume =
        ∫ u in (Real.sqrt n) • zeroPeakBox D δ,
          coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u) ^ (2 * n) ∂volume := by
    -- Proof comment: rewrite the whole-space integral of the indicator as the set integral.
    simpa [rescaledZeroPeakIntegrand] using
      (integral_indicator
        (μ := (volume : Measure (Fin D → ℝ)))
        (f := fun v : Fin D → ℝ ↦
          coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • v) ^ (2 * n))
        (((measurableSet_zeroPeakBox D δ).const_smul_of_ne_zero hsqrt_ne)))
  calc
    (n : ℝ) ^ ((D : ℝ) / 2) *
        (((2 * Real.pi) ^ D)⁻¹ *
          ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume)
      = ((2 * Real.pi) ^ D)⁻¹ *
          ((Real.sqrt n) ^ D *
            ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume) := by
            rw [hpow]
            ring
    _ = ((2 * Real.pi) ^ D)⁻¹ *
          ∫ u in (Real.sqrt n) • zeroPeakBox D δ,
            coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u) ^ (2 * n) ∂volume := by
            simpa [smul_eq_mul] using congrArg (((2 * Real.pi) ^ D)⁻¹ * ·) hset.symm
    _ = ((2 * Real.pi) ^ D)⁻¹ * ∫ u, rescaledZeroPeakIntegrand D n δ u ∂volume := by
            rw [hindicator]

/-- The quadratic cosine defect is exactly the square of the sinc
profile. -/
private lemma two_mul_cos_sub_one_eq_neg_sq_mul_sinc_sq
    (x : ℝ) :
    2 * (Real.cos x - 1) = -(x ^ (2 : ℕ) * (Real.sinc (x / 2)) ^ (2 : ℕ)) := by
  -- Proof comment: rewrite `1 - cos x` through the half-angle identity and then package the
  -- quotient with `Real.sinc`.
  by_cases hx : x = 0
  · simp [hx]
  have hx2 : x / 2 ≠ 0 := by
    exact div_ne_zero hx two_ne_zero
  have hsin :
      Real.sin (x / 2) ^ (2 : ℕ) = (1 - Real.cos x) / 2 := by
    have hsin' : Real.sin (x / 2) ^ (2 : ℕ) = 1 / 2 - Real.cos x / 2 := by
      simpa [two_mul] using (Real.sin_sq_eq_half_sub (x / 2))
    linarith
  calc
    2 * (Real.cos x - 1) = -(4 * Real.sin (x / 2) ^ (2 : ℕ)) := by
      rw [hsin]
      ring
    _ = -(x ^ (2 : ℕ) * (Real.sin (x / 2) / (x / 2)) ^ (2 : ℕ)) := by
      field_simp [hx2]
      ring
    _ = -(x ^ (2 : ℕ) * (Real.sinc (x / 2)) ^ (2 : ℕ)) := by
      rw [Real.sinc_of_ne_zero hx2]

/-- After the `√n` rescaling, the coordinate symbol converges
pointwise to its peak value `1`. -/
private lemma coordinateSimpleWalkSymbol_rescaled_tendsto_one
    {D : ℕ} [NeZero D] (u : Fin D → ℝ) :
    Tendsto (fun n : ℕ ↦ coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u))
      atTop
      (nhds 1) := by
  have hInvSqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt n : ℝ)⁻¹) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hArg :
      Tendsto (fun n : ℕ ↦ ((Real.sqrt n)⁻¹ : ℝ) • u) atTop (nhds (0 : Fin D → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro i
    simpa [Pi.smul_apply, mul_comm] using (hInvSqrt.const_mul (u i))
  have hZero : coordinateSimpleWalkSymbol D (0 : Fin D → ℝ) = 1 := by
    simp [coordinateSimpleWalkSymbol, simpleWalkSymbol]
  -- Proof comment: the rescaled argument tends to the origin coordinatewise, and the symbol is
  -- continuous there.
  simpa [Function.comp_def, hZero] using
    ((continuous_coordinateSimpleWalkSymbol D).continuousAt.tendsto.comp hArg)

/-- The first-order logarithmic exponent of the rescaled coordinate
symbol converges to the Gaussian quadratic form. -/
private lemma coordinateSimpleWalkSymbol_rescaledLinearTerm_tendsto
    {D : ℕ} [NeZero D] (u : Fin D → ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (2 * n : ℝ) * (coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u) - 1))
      atTop
      (nhds (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D))) := by
  have hInvSqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt n : ℝ)⁻¹) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  have hCoord :
      ∀ i : Fin D,
        Tendsto
          (fun n : ℕ ↦
            (2 * n : ℝ) * (Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) - 1))
          atTop
          (nhds (-(u i ^ (2 : ℕ)))) := by
    intro i
    let g : ℕ → ℝ :=
      fun n ↦ (Real.sinc ((((Real.sqrt n)⁻¹ : ℝ) * u i) / 2)) ^ (2 : ℕ)
    have hg : Tendsto g atTop (nhds 1) := by
      have hz :
          Tendsto
            (fun n : ℕ ↦ ((((Real.sqrt n)⁻¹ : ℝ) * u i) / 2))
            atTop
            (nhds 0) := by
        have hmul : Tendsto
            (fun n : ℕ ↦ (((Real.sqrt n)⁻¹ : ℝ) * u i))
            atTop
            (nhds 0) := by
          simpa [mul_comm] using (hInvSqrt.const_mul (u i))
        simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
          (hmul.const_mul ((2 : ℝ)⁻¹))
      simpa [g, Function.comp_def] using
        ((((Real.continuous_sinc.continuousAt).pow 2).tendsto.comp hz))
    have hEq :
        (fun n : ℕ ↦
          (2 * n : ℝ) * (Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) - 1)) =ᶠ[atTop]
          fun n ↦ -(u i ^ (2 : ℕ)) * g n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.succ_le_iff.mp hn).ne'
      have hnpos : 0 < (n : ℝ) := by
        exact Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
      have hsqrt_ne : (Real.sqrt n : ℝ) ≠ 0 := by
        exact Real.sqrt_ne_zero'.2 hnpos
      have hsq :
          (n : ℝ) * ((((Real.sqrt n)⁻¹ : ℝ) * u i) ^ (2 : ℕ)) = u i ^ (2 : ℕ) := by
        field_simp [pow_two, hsqrt_ne]
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
      calc
        (2 * n : ℝ) * (Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) - 1)
            = (n : ℝ) * (2 * (Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) - 1)) := by
                ring
        _ = (n : ℝ) *
              (-
                ((((Real.sqrt n)⁻¹ : ℝ) * u i) ^ (2 : ℕ) *
                  (Real.sinc ((((Real.sqrt n)⁻¹ : ℝ) * u i) / 2)) ^ (2 : ℕ))) := by
                rw [two_mul_cos_sub_one_eq_neg_sq_mul_sinc_sq]
        _ = -((n : ℝ) * ((((Real.sqrt n)⁻¹ : ℝ) * u i) ^ (2 : ℕ))) * g n := by
              simp [g, mul_assoc]
        _ = -(u i ^ (2 : ℕ)) * g n := by
              rw [hsq]
    -- Proof comment: the sinc factor tends to `1`, so the scaled cosine defect tends to `-u_i^2`.
    have hLimit :
        Tendsto (fun n : ℕ ↦ -(u i ^ (2 : ℕ)) * g n) atTop (nhds (-(u i ^ (2 : ℕ)))) := by
      simpa using (hg.const_mul (-(u i ^ (2 : ℕ))))
    exact hLimit.congr' hEq.symm
  have hD0 : (D : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne D)
  have hRewrite :
      (fun n : ℕ ↦
        (2 * n : ℝ) * (coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u) - 1)) =
        fun n : ℕ ↦
          (D : ℝ)⁻¹ *
            ∑ i : Fin D, (2 * n : ℝ) * (Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) - 1) := by
    funext n
    calc
      (2 * n : ℝ) * (coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u) - 1)
          = (2 * n : ℝ) *
              ((D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) - 1) := by
                simp [coordinateSimpleWalkSymbol, simpleWalkSymbol, Pi.smul_apply]
      _ = (D : ℝ)⁻¹ *
            ((2 * n : ℝ) * ∑ i : Fin D, Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) -
              (2 * n : ℝ) * D) := by
              field_simp [hD0]
      _ = (D : ℝ)⁻¹ *
            ((2 * n : ℝ) * ∑ i : Fin D, Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) -
              ∑ _i : Fin D, (2 * n : ℝ)) := by
              congr 1
              simp [Finset.sum_const, Fintype.card_fin]
              ring
      _ = (D : ℝ)⁻¹ *
            ∑ i : Fin D, ((2 * n : ℝ) * Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) - (2 * n : ℝ)) := by
              congr 1
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = (D : ℝ)⁻¹ *
            ∑ i : Fin D, (2 * n : ℝ) * (Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) - 1) := by
              refine congrArg ((D : ℝ)⁻¹ * ·) ?_
              refine Finset.sum_congr rfl ?_
              intro i hi
              ring
  have hSum :
      Tendsto
        (fun n : ℕ ↦
          (D : ℝ)⁻¹ *
            ∑ i : Fin D, (2 * n : ℝ) * (Real.cos (((Real.sqrt n)⁻¹ : ℝ) * u i) - 1))
        atTop
        (nhds ((D : ℝ)⁻¹ * ∑ i : Fin D, -(u i ^ (2 : ℕ)))) := by
    exact
      (tendsto_finsetSum Finset.univ fun i _ ↦ hCoord i).const_mul ((D : ℝ)⁻¹)
  have hTarget :
      (D : ℝ)⁻¹ * ∑ i : Fin D, -(u i ^ (2 : ℕ)) =
        -((D : ℝ)⁻¹ * ∑ i : Fin D, u i ^ (2 : ℕ)) := by
    have hsumneg :
        ∑ i : Fin D, -(u i ^ (2 : ℕ)) = -∑ i : Fin D, u i ^ (2 : ℕ) := by
      rw [Finset.sum_neg_distrib]
    rw [hsumneg]
    ring
  -- Proof comment: after expanding the coordinate average, the limit is the average of the
  -- coordinatewise quadratic defects.
  rw [hRewrite]
  simpa [div_eq_mul_inv, hTarget, mul_comm, mul_left_comm, mul_assoc] using hSum

/-- Every fixed vector eventually lies inside the expanding scaled
zero-peak box. -/
private lemma eventually_mem_scaledZeroPeakBox
    {D : ℕ} {δ : ℝ} (hδ : 0 < δ) (u : Fin D → ℝ) :
    ∀ᶠ n : ℕ in atTop, u ∈ (Real.sqrt n) • zeroPeakBox D δ := by
  let M : ℝ := ∑ i : Fin D, |u i|
  have hM : ∀ i : Fin D, |u i| ≤ M := by
    intro i
    dsimp [M]
    simpa using
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j)) (by simp : i ∈ Finset.univ))
  have hsqrt :
      Tendsto (fun n : ℕ ↦ δ * Real.sqrt n) atTop atTop := by
    exact Tendsto.const_mul_atTop hδ
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hEvent : ∀ᶠ n : ℕ in atTop, M ≤ δ * Real.sqrt n := by
    exact (tendsto_atTop.1 hsqrt) M
  filter_upwards [eventually_ge_atTop 1, hEvent] with n hn hnM
  have hsqrt_pos : 0 < (Real.sqrt n : ℝ) := by
    exact Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.mp hn))
  refine ⟨(Real.sqrt n)⁻¹ • u, ?_, ?_⟩
  · intro i
    have hcoord : |u i| ≤ δ * Real.sqrt n := le_trans (hM i) hnM
    change |((Real.sqrt n)⁻¹ : ℝ) * u i| ≤ δ
    rw [abs_mul, abs_inv, abs_of_pos hsqrt_pos]
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((div_le_iff₀ hsqrt_pos).2 hcoord : |u i| / Real.sqrt n ≤ δ)
  · ext i
    simp [Pi.smul_apply, hsqrt_pos.ne']

/-- At frequency `u / √n`, the squared symbol minus one, multiplied by `n`,
converges to `-∑ᵢ uᵢ² / D`. -/
private lemma coordinateSimpleWalkSymbol_rescaledSquareTerm_tendsto
    {D : ℕ} [NeZero D] (u : Fin D → ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * (coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u) ^ 2 - 1))
      atTop
      (nhds (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D))) := by
  let a : ℕ → ℝ := fun n ↦ coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u)
  have hOne : Tendsto a atTop (nhds 1) :=
    coordinateSimpleWalkSymbol_rescaled_tendsto_one (D := D) u
  have hHalf :
      Tendsto (fun n : ℕ ↦ (a n + 1) / 2) atTop (nhds 1) := by
    -- Proof comment: the prefactor `(aₙ + 1) / 2` tends to `1` because `aₙ → 1`.
    have hAdd : Tendsto (fun n : ℕ ↦ a n + 1) atTop (nhds 2) := by
      have hConst : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
      convert hOne.add hConst using 1
      norm_num
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      hAdd.const_mul ((2 : ℝ)⁻¹)
  have hEq :
      (fun n : ℕ ↦ (n : ℝ) * (a n ^ 2 - 1)) =
        fun n : ℕ ↦ ((a n + 1) / 2) * ((2 * n : ℝ) * (a n - 1)) := by
    funext n
    ring
  -- Proof comment: factor `aₙ² - 1` as `(aₙ + 1)(aₙ - 1)` and reuse the already proved linear
  -- limit for `(2n)(aₙ - 1)`.
  rw [hEq]
  simpa using hHalf.mul (coordinateSimpleWalkSymbol_rescaledLinearTerm_tendsto (D := D) u)

/-- The rescaled indicator integrand converges pointwise to the
Gaussian profile on `ℝ^D`. -/
private lemma rescaledZeroPeakIntegrand_tendsto_gaussian
    {D : ℕ} [NeZero D] {δ : ℝ} (hδ : 0 < δ) (u : Fin D → ℝ) :
    Tendsto
      (fun n : ℕ ↦ rescaledZeroPeakIntegrand D n δ u)
      atTop
      (nhds (Real.exp (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D)))) := by
  let a : ℕ → ℝ := fun n ↦ coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u)
  have hSupport :
      (fun n : ℕ ↦ rescaledZeroPeakIntegrand D n δ u) =ᶠ[atTop]
        fun n : ℕ ↦ a n ^ (2 * n) := by
    filter_upwards [eventually_mem_scaledZeroPeakBox (D := D) hδ u] with n hn
    -- Proof comment: once `u` is inside the scaled box, the indicator disappears.
    simp [rescaledZeroPeakIntegrand, a, hn]
  have hPow :
      (fun n : ℕ ↦ a n ^ (2 * n)) =
        fun n : ℕ ↦ (1 + (a n ^ 2 - 1)) ^ n := by
    funext n
    calc
      a n ^ (2 * n) = (a n ^ 2) ^ n := by rw [pow_mul]
      _ = (1 + (a n ^ 2 - 1)) ^ n := by
            congr 1
            ring
  have hMain :
      Tendsto
        (fun n : ℕ ↦ a n ^ (2 * n))
        atTop
        (nhds (Real.exp (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D)))) := by
    -- Proof comment: the square-normalized exponent is exactly the input expected by the
    -- standard `exp` limit for `(1 + gₙ)^n`.
    rw [hPow]
    exact Real.tendsto_one_add_pow_exp_of_tendsto
      (coordinateSimpleWalkSymbol_rescaledSquareTerm_tendsto (D := D) u)
  exact hMain.congr' hSupport.symm

/-- The rescaled zero-peak integrand is dominated by an explicit
integrable Gaussian. -/
private lemma rescaledZeroPeakIntegrand_norm_le_expGaussian
    {D : ℕ} [NeZero D] {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (u : Fin D → ℝ) :
    ‖rescaledZeroPeakIntegrand D n δ u‖ ≤
      Real.exp (-((2 / (Real.pi ^ 2 * D : ℝ)) * ∑ i : Fin D, u i ^ (2 : ℕ))) := by
  by_cases hu : u ∈ (Real.sqrt n) • zeroPeakBox D δ
  · rcases hu with ⟨x, hx, rfl⟩
    have hsqrt_pos : 0 < (Real.sqrt n : ℝ) := by
      exact Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.succ_le_iff.mp hn))
    let a : ℝ := coordinateSimpleWalkSymbol D x
    let s : ℝ := (2 / (Real.pi ^ 2 * D : ℝ)) * ∑ i : Fin D, x i ^ (2 : ℕ)
    have hx_one : ∀ i : Fin D, |x i| ≤ 1 := by
      intro i
      exact le_trans (hx i) hδle
    have hcos_nonneg : ∀ i : Fin D, 0 ≤ Real.cos (x i) := by
      intro i
      exact (Real.cos_pos_of_le_one (hx_one i)).le
    have ha_nonneg : 0 ≤ a := by
      -- Proof comment: every cosine term is nonnegative on the small box, so their average is.
      dsimp [a, coordinateSimpleWalkSymbol, simpleWalkSymbol]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hcos_nonneg i)
    have ha_le_one : a ≤ 1 := by
      have habs := simpleWalkSymbol_abs_le_one (D := D) (t := WithLp.toLp 2 x)
      have habs' : |a| ≤ 1 := by
        simpa [a, coordinateSimpleWalkSymbol] using habs
      simpa [abs_of_nonneg ha_nonneg] using habs'
    have hcos_bound : ∀ i : Fin D, Real.cos (x i) ≤ 1 - (2 / Real.pi ^ 2) * x i ^ (2 : ℕ) := by
      intro i
      have hpi : |x i| ≤ Real.pi := by
        linarith [hx_one i, Real.pi_gt_three]
      simpa using Real.cos_le_one_sub_mul_cos_sq hpi
    have hsum_bound :
        ∑ i : Fin D, Real.cos (x i) ≤
          ∑ i : Fin D, (1 - (2 / Real.pi ^ 2) * x i ^ (2 : ℕ)) := by
      exact Finset.sum_le_sum fun i _ ↦ hcos_bound i
    have hD0 : (D : ℝ) ≠ 0 := by
      exact_mod_cast (NeZero.ne D)
    have hsum_eval :
        ∑ i : Fin D, (1 - (2 / Real.pi ^ 2) * x i ^ (2 : ℕ)) =
          (D : ℝ) - (2 / Real.pi ^ 2) * ∑ i : Fin D, x i ^ (2 : ℕ) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      simp [Finset.sum_const, Fintype.card_fin, mul_comm]
    have ha_bound : a ≤ 1 - s := by
      -- Proof comment: averaging the coordinatewise cosine inequality gives the explicit
      -- quadratic defect bound for the full symbol.
      calc
        a = (D : ℝ)⁻¹ * ∑ i : Fin D, Real.cos (x i) := by
              rfl
        _ ≤ (D : ℝ)⁻¹ * ∑ i : Fin D, (1 - (2 / Real.pi ^ 2) * x i ^ (2 : ℕ)) := by
              refine mul_le_mul_of_nonneg_left hsum_bound ?_
              positivity
        _ = (D : ℝ)⁻¹ * ((D : ℝ) - (2 / Real.pi ^ 2) * ∑ i : Fin D, x i ^ (2 : ℕ)) := by
              rw [hsum_eval]
        _ = 1 - s := by
              dsimp [s]
              field_simp [hD0]
    have hsum_sq_le : ∑ i : Fin D, x i ^ (2 : ℕ) ≤ (D : ℝ) * δ ^ (2 : ℕ) := by
      calc
        ∑ i : Fin D, x i ^ (2 : ℕ) ≤ ∑ i : Fin D, δ ^ (2 : ℕ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hxlo : -δ ≤ x i := (abs_le.mp (hx i)).1
              have hxhi : x i ≤ δ := (abs_le.mp (hx i)).2
              nlinarith
        _ = (D : ℝ) * δ ^ (2 : ℕ) := by
              simp [Finset.sum_const, Fintype.card_fin]
    have hs_le_one : s ≤ 1 := by
      have hs_nonneg : 0 ≤ (2 / (Real.pi ^ 2 * D : ℝ)) := by positivity
      calc
        s ≤ (2 / (Real.pi ^ 2 * D : ℝ)) * ((D : ℝ) * δ ^ (2 : ℕ)) := by
              dsimp [s]
              exact mul_le_mul_of_nonneg_left hsum_sq_le hs_nonneg
        _ = (2 / Real.pi ^ 2) * δ ^ (2 : ℕ) := by
              field_simp [hD0]
        _ ≤ (2 / Real.pi ^ 2) * 1 := by
              gcongr
              nlinarith [hδ.le, hδle]
        _ ≤ 1 := by
              have hpi_sq_pos : 0 < Real.pi ^ (2 : ℕ) := by positivity
              have hdiv : (2 : ℝ) / Real.pi ^ (2 : ℕ) ≤ 1 := by
                rw [div_le_iff₀ hpi_sq_pos]
                nlinarith [Real.pi_gt_three]
              simpa using hdiv
    have ha_pow_le : a ^ (2 * n) ≤ a ^ n := by
      calc
        a ^ (2 * n) = (a ^ 2) ^ n := by rw [pow_mul]
        _ ≤ a ^ n := by
              have ha2le : a ^ 2 ≤ a := by
                nlinarith [ha_nonneg, ha_le_one]
              simpa using pow_le_pow_left₀ (sq_nonneg a) ha2le n
    have hPowExp : a ^ n ≤ Real.exp (-((n : ℝ) * s)) := by
      have hn0 : (n : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.succ_le_iff.mp hn).ne'
      have hpow :
          a ^ n ≤ (1 - ((n : ℝ) * s) / n) ^ n := by
        have hrewrite : 1 - ((n : ℝ) * s) / n = 1 - s := by
          field_simp [hn0]
        rw [hrewrite]
        exact pow_le_pow_left₀ ha_nonneg ha_bound n
      have ht : (n : ℝ) * s ≤ n := by
        calc
          (n : ℝ) * s ≤ (n : ℝ) * 1 := by
                exact mul_le_mul_of_nonneg_left hs_le_one (Nat.cast_nonneg n)
          _ = n := by ring
      exact hpow.trans (Real.one_sub_div_pow_le_exp_neg ht)
    have hsum_scale :
        ∑ i : Fin D, (((Real.sqrt n : ℝ) * x i) ^ (2 : ℕ)) =
          (n : ℝ) * ∑ i : Fin D, x i ^ (2 : ℕ) := by
      calc
        ∑ i : Fin D, (((Real.sqrt n : ℝ) * x i) ^ (2 : ℕ))
            = ∑ i : Fin D, ((Real.sqrt n : ℝ) ^ (2 : ℕ) * x i ^ (2 : ℕ)) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                rw [pow_two, pow_two]
                ring
        _ = (Real.sqrt n : ℝ) ^ (2 : ℕ) * ∑ i : Fin D, x i ^ (2 : ℕ) := by
              rw [Finset.mul_sum]
        _ = (n : ℝ) * ∑ i : Fin D, x i ^ (2 : ℕ) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    have hmem : (Real.sqrt n) • x ∈ (Real.sqrt n) • zeroPeakBox D δ := ⟨x, hx, rfl⟩
    have hArg :
        (((Real.sqrt n)⁻¹ : ℝ) • ((Real.sqrt n : ℝ) • x) : Fin D → ℝ) = x := by
      ext i
      simp [Pi.smul_apply, hsqrt_pos.ne']
    have hsum_scale' :
        ∑ i : Fin D, (((Real.sqrt n : ℝ) • x) i) ^ (2 : ℕ) =
          (n : ℝ) * ∑ i : Fin D, x i ^ (2 : ℕ) := by
      simpa [Pi.smul_apply] using hsum_scale
    have hIntegrand :
        rescaledZeroPeakIntegrand D n δ ((Real.sqrt n : ℝ) • x) = a ^ (2 * n) := by
      rw [rescaledZeroPeakIntegrand, Set.indicator_of_mem hmem, hArg]
    calc
      ‖rescaledZeroPeakIntegrand D n δ ((Real.sqrt n : ℝ) • x)‖ = a ^ (2 * n) := by
            rw [hIntegrand, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha_nonneg _)]
      _ ≤ a ^ n := ha_pow_le
      _ ≤ Real.exp (-((n : ℝ) * s)) := hPowExp
      _ = Real.exp
            (-((2 / (Real.pi ^ 2 * D : ℝ)) *
              ∑ i : Fin D, (((Real.sqrt n : ℝ) • x) i) ^ (2 : ℕ))) := by
              have hscaled :
                  (n : ℝ) * ((2 / (Real.pi ^ 2 * D : ℝ)) * ∑ i : Fin D, x i ^ (2 : ℕ)) =
                    (2 / (Real.pi ^ 2 * D : ℝ)) *
                      ∑ i : Fin D, (((Real.sqrt n : ℝ) • x) i) ^ (2 : ℕ) := by
                rw [hsum_scale']
                ring
              simpa [s] using congrArg Neg.neg hscaled
  · -- Proof comment: away from the scaled box the integrand vanishes, so the Gaussian bound is
    -- immediate.
    simp [rescaledZeroPeakIntegrand, hu, le_of_lt (Real.exp_pos _)]

/-- The explicit Gaussian majorant used in the dominated-convergence
step is integrable on the coordinate model `Fin D → ℝ`. -/
private lemma integrable_coordinateGaussianMajorant
    {D : ℕ} [NeZero D] :
    Integrable (fun u : Fin D → ℝ ↦
      Real.exp (-((2 / (Real.pi ^ 2 * D : ℝ)) * ∑ i : Fin D, u i ^ (2 : ℕ)))) := by
  let b : ℝ := 2 / (Real.pi ^ 2 * D : ℝ)
  have hb : 0 < b := by
    -- Proof comment: the Gaussian coefficient is positive because `D ≠ 0`.
    dsimp [b]
    have hDpos : 0 < (D : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
    have hden : 0 < (Real.pi ^ 2 * D : ℝ) := by
      positivity
    exact div_pos two_pos hden
  have hComplex :
      Integrable (fun u : Fin D → ℝ ↦
        Complex.exp (-((b : ℂ) * ∑ i : Fin D, (u i : ℂ) ^ (2 : ℕ)))) := by
    -- Proof comment: this is the coordinate-space complex Gaussian integrability theorem with
    -- zero linear term.
    simpa [b, Finset.mul_sum, neg_mul, add_comm, add_left_comm, add_assoc] using
      (GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := Fin D) (b := (b : ℂ))
        (c := fun _ : Fin D ↦ (0 : ℂ)) (show 0 < (b : ℂ).re by simpa using hb))
  -- Proof comment: the norm of the complex Gaussian is exactly the real-valued majorant.
  convert hComplex.norm using 1 with u
  ext u
  rw [Complex.norm_exp]
  simp_rw [← Complex.ofReal_pow]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]

/-- Each rescaled zero-peak integrand is a measurable indicator of a
continuous symbol profile. -/
private lemma aestronglyMeasurable_rescaledZeroPeakIntegrand
    {D n : ℕ} {δ : ℝ} :
    AEStronglyMeasurable (rescaledZeroPeakIntegrand D n δ) volume := by
  have hBase :
      AEStronglyMeasurable
        (fun u : Fin D → ℝ ↦ coordinateSimpleWalkSymbol D ((Real.sqrt n)⁻¹ • u) ^ (2 * n)) := by
    -- Proof comment: scalar multiplication by the fixed factor `(√n)⁻¹` preserves measurability,
    -- and the symbol itself is continuous.
    exact
      ((continuous_coordinateSimpleWalkSymbol D).comp
        (continuous_id.const_smul ((Real.sqrt n)⁻¹))).pow (2 * n) |>.aestronglyMeasurable
  -- Proof comment: the rescaled integrand is the indicator of the measurable scaled box applied
  -- to that measurable profile.
  exact hBase.indicator ((measurableSet_zeroPeakBox D δ).const_smul₀ (Real.sqrt n))

/-- The Gaussian limit profile has the expected total mass on the
coordinate model `Fin D → ℝ`. -/
private lemma coordinateGaussianIntegral_eq
    {D : ℕ} [NeZero D] :
    ∫ u : Fin D → ℝ, Real.exp (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D)) ∂volume =
      (Real.pi * D) ^ ((D : ℝ) / 2) := by
  have hMap :
      Measure.map (MeasurableEquiv.toLp 2 (Fin D → ℝ)) (volume : Measure (Fin D → ℝ)) =
        (volume : Measure (EuclideanSpace ℝ (Fin D))) := by
    exact (PiLp.volume_preserving_toLp (ι := Fin D)).map_eq
  have hTransport :=
    integral_map_equiv
      (μ := (volume : Measure (Fin D → ℝ)))
      (MeasurableEquiv.toLp 2 (Fin D → ℝ))
      (fun v : EuclideanSpace ℝ (Fin D) ↦
        Real.exp (-((∑ i : Fin D, v i ^ (2 : ℕ)) / D)))
  -- Proof comment: `PiLp.volume_preserving_toLp` transports the coordinate integral to the
  -- Euclidean-space Gaussian integral already proved above.
  rw [hMap] at hTransport
  calc
    ∫ u : Fin D → ℝ, Real.exp (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D)) ∂volume
        = ∫ v : EuclideanSpace ℝ (Fin D),
            Real.exp (-((∑ i : Fin D, v i ^ (2 : ℕ)) / D)) ∂volume := by
              simpa [Function.comp_def] using hTransport.symm
    _ = (Real.pi * D) ^ ((D : ℝ) / 2) := simpleWalkGaussianIntegral_eq (D := D)

/-- Dominated convergence upgrades the rescaled zero-peak integral to
the Gaussian integral on the coordinate model. -/
private lemma rescaledZeroPeakIntegral_tendsto_gaussian
    {D : ℕ} [NeZero D] {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ 1) :
    Tendsto
      (fun n : Nat ↦ ∫ u, rescaledZeroPeakIntegrand D n δ u ∂volume)
      atTop
      (nhds (∫ u : Fin D → ℝ, Real.exp (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D)) ∂volume)) := by
  -- Proof comment: the pointwise Gaussian limit and the explicit integrable majorant are already
  -- available, so the remaining step is a standard dominated-convergence application.
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (μ := volume)
    (F := fun n : Nat ↦ rescaledZeroPeakIntegrand D n δ)
    (f := fun u : Fin D → ℝ ↦ Real.exp (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D)))
    (fun u : Fin D → ℝ ↦
      Real.exp (-((2 / (Real.pi ^ 2 * D : ℝ)) * ∑ i : Fin D, u i ^ (2 : ℕ)))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n ↦
      aestronglyMeasurable_rescaledZeroPeakIntegrand (D := D) (n := n) (δ := δ)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact Filter.Eventually.of_forall fun u ↦
      rescaledZeroPeakIntegrand_norm_le_expGaussian (D := D) hδ hδle hn u
  · exact integrable_coordinateGaussianMajorant (D := D)
  · exact Eventually.of_forall fun u ↦
      rescaledZeroPeakIntegrand_tendsto_gaussian (D := D) hδ u

/-- After inserting the Gaussian mass, the remaining normalization
constant simplifies to the local-limit constant `(4π / D)^(-D/2)`. -/
private lemma scaledCoordinateGaussianIntegral_eq
    {D : ℕ} [NeZero D] :
    ((2 * Real.pi : ℝ) ^ D)⁻¹ *
        (∫ u : Fin D → ℝ, Real.exp (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D)) ∂volume) =
      (4 * Real.pi / D) ^ (-(D : ℝ) / 2) := by
  have hD0 : (D : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne D)
  let α : ℝ := (D : ℝ) / 2
  let base : ℝ := 4 * Real.pi ^ (2 : ℕ)
  have hbase_nonneg : 0 ≤ base := by
    dsimp [base]
    positivity
  have hpiD_nonneg : 0 ≤ (Real.pi * D : ℝ) := by
    positivity
  have hbaseInv_nonneg : 0 ≤ base⁻¹ := by
    positivity
  have hTwoPiPow : ((2 * Real.pi : ℝ) ^ D) = base ^ α := by
    -- Proof comment: rewrite the integer power `(2π)^D` as an `rpow` with exponent `D / 2`.
    calc
      ((2 * Real.pi : ℝ) ^ D) = (2 * Real.pi : ℝ) ^ (D : ℝ) := by
        rw [Real.rpow_natCast]
      _ = (2 * Real.pi : ℝ) ^ (2 * α) := by
        congr 2
        dsimp [α]
        ring
      _ = ((2 * Real.pi : ℝ) ^ (2 : ℕ)) ^ α := by
        simpa using
          (Real.rpow_natCast_mul (show 0 ≤ (2 * Real.pi : ℝ) by positivity) 2 α)
      _ = base ^ α := by
        dsimp [base]
        congr 1
        ring
  rw [coordinateGaussianIntegral_eq (D := D)]
  calc
    (((2 * Real.pi : ℝ) ^ D)⁻¹) * (Real.pi * D) ^ α
        = ((base ^ α)⁻¹) * (Real.pi * D) ^ α := by
            rw [hTwoPiPow]
    _ = (base ^ (-α)) * (Real.pi * D) ^ α := by
          rw [Real.rpow_neg hbase_nonneg]
    _ = ((base⁻¹) ^ α) * (Real.pi * D) ^ α := by
          rw [Real.rpow_neg_eq_inv_rpow]
    _ = (base⁻¹ * (Real.pi * D)) ^ α := by
          rw [← Real.mul_rpow hbaseInv_nonneg hpiD_nonneg]
    _ = (D / (4 * Real.pi)) ^ α := by
          dsimp [base]
          congr 1
          field_simp [show (Real.pi : ℝ) ≠ 0 by positivity]
    _ = ((4 * Real.pi / D)⁻¹) ^ α := by
          congr 1
          field_simp [hD0, show (Real.pi : ℝ) ≠ 0 by positivity]
    _ = (4 * Real.pi / D) ^ (-α) := by
          rw [← Real.rpow_neg_eq_inv_rpow]
    _ = (4 * Real.pi / D) ^ (-(D : ℝ) / 2) := by
          congr 1
          dsimp [α]
          ring

/-- The zero-peak chart contributes exactly one copy of the Gaussian
local-limit constant after the rescaling step. -/
private lemma simpleWalkSymbol_zeroPeakContribution_tendsto
    {D : ℕ} [NeZero D] {δ : ℝ}
    (hδ : 0 < δ) (hδle : δ ≤ 1) :
    Tendsto
      (fun n : Nat =>
        (n : ℝ) ^ ((D : ℝ) / 2) *
          (((2 * Real.pi) ^ D)⁻¹ *
            ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume))
      atTop
      (nhds ((4 * Real.pi / D) ^ (-(D : ℝ) / 2))) := by
  -- At positive times, rescaling identifies the peak integral with a whole-space integral.
  have hRewrite :
      (fun n : Nat =>
        (n : ℝ) ^ ((D : ℝ) / 2) *
          (((2 * Real.pi) ^ D)⁻¹ *
            ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume)) =ᶠ[atTop]
        fun n : Nat =>
          ((2 * Real.pi : ℝ) ^ D)⁻¹ *
            ∫ u, rescaledZeroPeakIntegrand D n δ u ∂volume := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    -- Proof comment: on the tail `n ≥ 1`, the scaling identity rewrites the small-box integral
    -- into the whole-space integral of the rescaled indicator integrand.
    simpa using zeroPeakScaledIndicatorIntegral_eq (D := D) (δ := δ) (n := n) hn
  have hRescaled :
      Tendsto
        (fun n : Nat =>
          ((2 * Real.pi : ℝ) ^ D)⁻¹ *
            ∫ u, rescaledZeroPeakIntegrand D n δ u ∂volume)
        atTop
        (nhds
          (((2 * Real.pi : ℝ) ^ D)⁻¹ *
            ∫ u : Fin D → ℝ, Real.exp (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D)) ∂volume)) := by
    -- Proof comment: dominated convergence computes the rescaled integral limit, and the outer
    -- Fourier normalization factor is constant.
    exact
      (rescaledZeroPeakIntegral_tendsto_gaussian (D := D) hδ hδle).const_mul
        (((2 * Real.pi : ℝ) ^ D)⁻¹)
  have hLimitValue :
      (((2 * Real.pi : ℝ) ^ D)⁻¹ *
        ∫ u : Fin D → ℝ, Real.exp (-((∑ i : Fin D, u i ^ (2 : ℕ)) / D)) ∂volume) =
        (4 * Real.pi / D) ^ (-(D : ℝ) / 2) :=
    scaledCoordinateGaussianIntegral_eq (D := D)
  -- Proof comment: after the tail rewrite, the main theorem is exactly the normalized Gaussian
  -- integral limit.
  have hRescaled' :
      Tendsto
        (fun n : Nat =>
          ((2 * Real.pi : ℝ) ^ D)⁻¹ *
            ∫ u, rescaledZeroPeakIntegrand D n δ u ∂volume)
        atTop
        (nhds ((4 * Real.pi / D) ^ (-(D : ℝ) / 2))) := by
    simpa [hLimitValue] using hRescaled
  exact hRescaled'.congr' hRewrite.symm

/-- In positive dimension, the scaled even return probability of the symmetric simple random walk on
`ℤ^D` converges to the local-limit constant `2 * (4π / D)^(-D/2)`. -/
theorem tendsto_scaled_simpleSymmetricRandomWalk_returnProbability
    {D : Nat} [NeZero D] :
    Tendsto
      (fun n : Nat =>
        (n : ℝ) ^ ((D : ℝ) / 2) *
          ((((Kernel.translate ((symmetricSimpleRandomWalkStepPMF D).toMeasure) ^
            (2 * n)) (0 : LatticePoint D)).real ({0} : Set (LatticePoint D)))))
      atTop
      (nhds ((2 : ℝ) * (4 * Real.pi / D) ^ (-(D : ℝ) / 2))) := by
  let δ : ℝ := min (Real.pi / 8) 1
  let zeroTerm : Nat → ℝ := fun n =>
    (n : ℝ) ^ ((D : ℝ) / 2) *
      (((2 * Real.pi) ^ D)⁻¹ *
        ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume)
  let remainderTerm : Nat → ℝ := fun n =>
    (n : ℝ) ^ ((D : ℝ) / 2) *
      (((2 * Real.pi) ^ D)⁻¹ *
        ∫ x in wrappedRemainderBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume)
  let symbolTerm : Nat → ℝ := fun n =>
    (n : ℝ) ^ ((D : ℝ) / 2) *
      (((2 * Real.pi) ^ D)⁻¹ *
        ∫ t in latticeFrequencyCube D, simpleWalkSymbol D t ^ (2 * n) ∂volume)
  have hδ : 0 < δ := by
    -- Proof comment: the chosen peak width is a positive minimum of two positive numbers.
    dsimp [δ]
    exact lt_min (by positivity) zero_lt_one
  have hδle : δ ≤ 1 := by
    -- Proof comment: `δ` was chosen as a minimum with `1`, so this bound is immediate.
    dsimp [δ]
    exact min_le_right _ _
  have hδpi : 2 * δ < Real.pi := by
    -- Proof comment: `δ ≤ π/8` forces `2δ ≤ π/4`, and `π/4 < π`.
    dsimp [δ]
    calc
      2 * min (Real.pi / 8) 1 ≤ 2 * (Real.pi / 8) := by
        gcongr
        exact min_le_left _ _
      _ = Real.pi / 4 := by ring
      _ < Real.pi := by
        nlinarith [Real.pi_pos]
  have hCoordSplit :
      ∀ n : Nat,
        symbolTerm n = 2 * zeroTerm n + remainderTerm n := by
    intro n
    -- Proof comment: first transport the integral to the coordinate cube, then apply the wrapped
    -- peak decomposition there.
    have hSplit := simpleWalkSymbol_wrappedBoundarySplit (D := D) hδpi n
    calc
      symbolTerm n
          = (n : ℝ) ^ ((D : ℝ) / 2) *
              (((2 * Real.pi) ^ D)⁻¹ *
                ∫ x in coordinateFrequencyCube D,
                  coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume) := by
              dsimp [symbolTerm]
              congr 2
              simpa [coordinateFrequencyCube, coordinateSimpleWalkSymbol] using
                (coordinateIcoIntegralEqLatticeFrequencyCubeIntegral
                  (d := D)
                  (fun t : EuclideanSpace ℝ (Fin D) ↦ simpleWalkSymbol D t ^ (2 * n))).symm
      _ = (n : ℝ) ^ ((D : ℝ) / 2) *
            (((2 * Real.pi) ^ D)⁻¹ *
              (2 * ∫ x in zeroPeakBox D δ, coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume +
                ∫ x in wrappedRemainderBox D δ,
                  coordinateSimpleWalkSymbol D x ^ (2 * n) ∂volume)) := by
            rw [hSplit]
      _ = 2 * zeroTerm n + remainderTerm n := by
            dsimp [zeroTerm, remainderTerm]
            ring
  have hSmall :
      Tendsto zeroTerm atTop (nhds ((4 * Real.pi / D) ^ (-(D : ℝ) / 2))) := by
    simpa [zeroTerm] using simpleWalkSymbol_zeroPeakContribution_tendsto (D := D) hδ hδle
  have hRemainder :
      Tendsto remainderTerm atTop (nhds 0) := by
    simpa [remainderTerm] using simpleWalkSymbol_wrappedRemainder_tendsto_zero (D := D) hδ hδpi
  have hMain :
      Tendsto symbolTerm atTop (nhds ((2 : ℝ) * (4 * Real.pi / D) ^ (-(D : ℝ) / 2))) := by
    -- Proof comment: after the coordinate-cube split, the main term is the sum of two identical
    -- peak contributions and a negligible remainder.
    have hAsymptotic :
        Tendsto (fun n : Nat => 2 * zeroTerm n + remainderTerm n) atTop
          (nhds ((2 : ℝ) * (4 * Real.pi / D) ^ (-(D : ℝ) / 2) + 0)) := by
      exact (hSmall.const_mul 2).add hRemainder
    have hRewrite :
        symbolTerm = fun n : Nat => 2 * zeroTerm n + remainderTerm n := by
      funext n
      exact hCoordSplit n
    rw [hRewrite]
    simpa using hAsymptotic
  -- Proof comment: once the analytic limit for the symbol integral is proved, the theorem follows
  -- by rewriting the return mass with the cube-integral identity.
  simpa [symbolTerm, symmetricSimpleRandomWalkOriginMass_eq_symbolIntegral (D := D)] using hMain

end ProbabilityTheory
