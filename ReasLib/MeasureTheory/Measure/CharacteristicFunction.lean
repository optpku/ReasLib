/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
public import ReasLib.Analysis.Fourier.PositiveDefinite
public import ReasLib.Analysis.InnerProductSpace.ScalarCoordinate
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic
import ReasLib.Analysis.Complex.Phase
import ReasLib.MeasureTheory.Integral.Holder
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Characteristic functions of measures and probability laws

For real probability measures, unit modulus at a nonzero frequency
characterizes concentration on an affine integer lattice. Unit modulus along
nonzero frequencies tending to zero forces a point mass. In real inner
product spaces, a frequency where the characteristic function equals one
gives an almost-sure phase constraint and a period of the function.
The module also establishes positive semidefiniteness for finite Euclidean
measures, affine transformation and reflection formulas on the real line,
a finite-product sum formula, and uniform equicontinuity for tight families of Euclidean probability
measures.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

/-- If the characteristic function of a probability measure has modulus one at frequency
`u`, the Fourier kernel at `u` equals the characteristic function there almost everywhere. -/
lemma ae_innerProbChar_eq_charFun_of_norm_eq_one
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] (u : E)
    (hu : ‖charFun μ u‖ = 1) :
    ∀ᵐ x ∂μ, BoundedContinuousFunction.innerProbChar u x = charFun μ u := by
  have hnorm : ∀ᵐ x ∂μ, ‖BoundedContinuousFunction.innerProbChar u x‖ ≤ (1 : ℝ) := by
    -- The real Fourier kernel always has unit norm.
    filter_upwards [] with x
    rw [BoundedContinuousFunction.innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]
  rcases ae_eq_const_or_norm_integral_lt_of_norm_le_const
      (μ := μ) (f := BoundedContinuousFunction.innerProbChar u) (C := (1 : ℝ)) hnorm with
      hconst | hlt
  · -- In the equality case, the average is exactly the characteristic function.
    simpa [Filter.EventuallyEq, Function.const, average_eq_integral,
      charFun_eq_integral_innerProbChar] using hconst
  · -- The strict inequality branch contradicts `‖charFun μ u‖ = 1`.
    have hnormIntegral : ‖∫ x, BoundedContinuousFunction.innerProbChar u x ∂μ‖ = 1 := by
      rw [← charFun_eq_integral_innerProbChar, hu]
    have hge :
        μ.real Set.univ * (1 : ℝ) ≤ ‖∫ x, BoundedContinuousFunction.innerProbChar u x ∂μ‖ := by
      rw [hnormIntegral]
      simp
    exact False.elim (not_lt_of_ge hge hlt)

end MeasureTheory

namespace MeasureTheory.Measure

/-- Equal complex phases on the real line differ by an integral multiple
of `2π`. -/
private lemma exists_int_sub_mul_eq_of_exp_eq_exp {x y u : ℝ}
    (hxy : Complex.exp (x * u * Complex.I) = Complex.exp (y * u * Complex.I)) :
    ∃ z : ℤ, (x - y) * u = (2 * Real.pi : ℝ) * z := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp hxy
  -- Comparing imaginary parts recovers the real phase gap.
  have hzIm := congrArg Complex.im hz
  have hphase : x * u = y * u + (2 * Real.pi : ℝ) * z := by
    simpa [mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm] using hzIm
  refine ⟨z, ?_⟩
  calc
    (x - y) * u = x * u - y * u := by ring
    _ = (y * u + (2 * Real.pi : ℝ) * z) - y * u := by rw [hphase]
    _ = (2 * Real.pi : ℝ) * z := by ring

/-- A nonzero real cannot have phase `1` along a nonzero frequency
sequence with `|t n| → 0`. -/
private lemma eq_zero_of_exp_mul_I_eq_one_along_zero
    {t : ℕ → ℝ}
    (ht_zero : Tendsto (fun n ↦ |t n|) atTop (𝓝 0))
    (ht_nonzero : ∀ n, t n ≠ 0)
    {b : ℝ}
    (hb : ∀ n, Complex.exp (b * t n * Complex.I) = 1) :
    b = 0 := by
  by_contra hb0
  have hb_abs_pos : 0 < |b| := abs_pos.mpr hb0
  have hsmall : ∀ᶠ n in atTop, |t n| < (2 * Real.pi) / |b| :=
    ht_zero (Iio_mem_nhds <| by positivity)
  rcases mem_atTop_sets.mp hsmall with ⟨N, hN⟩
  obtain ⟨z, hz⟩ := exists_int_sub_mul_eq_of_exp_eq_exp
    (x := b) (y := 0) (u := t N) (by simpa using hb N)
  have hz_zero : z = 0 := by
    by_contra hz_ne
    have hz_cast : (1 : ℝ) ≤ |(z : ℝ)| := by
      exact_mod_cast Int.one_le_abs hz_ne
    have hz_lower : (2 * Real.pi : ℝ) ≤ |((2 * Real.pi : ℝ) * z)| := by
      calc
        (2 * Real.pi : ℝ) = (2 * Real.pi : ℝ) * 1 := by ring
        _ ≤ (2 * Real.pi : ℝ) * |(z : ℝ)| := by
          exact mul_le_mul_of_nonneg_left hz_cast Real.two_pi_pos.le
        _ = |((2 * Real.pi : ℝ) * z)| := by
          rw [abs_mul, abs_of_pos Real.two_pi_pos]
    have hz_upper : |((2 * Real.pi : ℝ) * z)| < 2 * Real.pi := by
      have hsmallN : |t N| < (2 * Real.pi) / |b| := hN N le_rfl
      calc
        |((2 * Real.pi : ℝ) * z)| = |(b - 0) * t N| := by rw [← hz]
        _ = |b * t N| := by simp
        _ = |b| * |t N| := by rw [abs_mul]
        _ < |b| * ((2 * Real.pi) / |b|) := mul_lt_mul_of_pos_left hsmallN hb_abs_pos
        _ = 2 * Real.pi := by
          field_simp [hb_abs_pos.ne']
    exact (not_lt_of_ge hz_lower hz_upper).elim
  have hbt : b * t N = 0 := by
    simpa [hz_zero] using hz
  have htN_zero : t N = 0 := (mul_eq_zero.mp hbt).resolve_left hb0
  exact ht_nonzero N htN_zero

/-- A probability law with full mass on a singleton is the corresponding
Dirac measure. -/
private lemma eq_diracMeasure_of_measure_singleton_eq_one {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {x : ℝ} (hx : μ ({x} : Set ℝ) = 1) :
    μ = Measure.dirac x := by
  have hae : ∀ᵐ y ∂μ, y ∈ ({x} : Set ℝ) :=
    (mem_ae_iff_prob_eq_one (measurableSet_singleton x)).2 hx
  -- Restricting to the singleton turns the law into the corresponding Dirac mass.
  calc
    μ = μ.restrict ({x} : Set ℝ) := (Measure.restrict_eq_self_of_ae_mem hae).symm
    _ = μ ({x} : Set ℝ) • Measure.dirac x := Measure.restrict_singleton μ x
    _ = Measure.dirac x := by rw [hx, one_smul]

/-- If the characteristic function has modulus `1` along a nonzero
sequence of frequencies tending to `0`, then the law is a Dirac mass. -/
theorem eq_dirac_of_norm_charFun_eq_one_along_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℕ → ℝ}
    (_ht_antitone : Antitone fun n ↦ |t n|)
    (ht_zero : Tendsto (fun n ↦ |t n|) atTop (𝓝 0))
    (ht_nonzero : ∀ n, t n ≠ 0)
    (hφ_unit : ∀ n, ‖charFun μ (t n)‖ = 1) :
    ∃ b : ℝ, μ = Measure.dirac b := by
  classical
  let S : Set ℝ := {x | ∀ n, BoundedContinuousFunction.innerProbChar (t n) x = charFun μ (t n)}
  have hSae : ∀ᵐ x ∂μ, x ∈ S := by
    -- Intersect the a.e. constancy statements for the whole frequency sequence.
    change ∀ᵐ x ∂μ, ∀ n : ℕ, BoundedContinuousFunction.innerProbChar (t n) x = charFun μ (t n)
    exact ae_all_iff.2 fun n ↦
      MeasureTheory.ae_innerProbChar_eq_charFun_of_norm_eq_one (t n) (hφ_unit n)
  have hSmeas : MeasurableSet S := by
    -- The common phase-agreement set is a countable intersection of closed equalizer sets.
    have hS_eq : S = ⋂ n : ℕ, {x | BoundedContinuousFunction.innerProbChar (t n) x =
        charFun μ (t n)} := by
      ext x
      simp [S]
    rw [hS_eq]
    refine MeasurableSet.iInter fun n : ℕ ↦ ?_
    exact (isClosed_eq (BoundedContinuousFunction.innerProbChar (t n)).continuous
      continuous_const).measurableSet
  have hSprob : μ S = 1 := (mem_ae_iff_prob_eq_one hSmeas).mp hSae
  have hSnonempty : S.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    simp [hEmpty] at hSprob
  obtain ⟨b, hbS⟩ := hSnonempty
  have hsingleton_ae : ∀ᵐ x ∂μ, x ∈ ({b} : Set ℝ) := by
    -- Any two points in the phase-agreement set must coincide by the small-frequency rigidity.
    refine hSae.mono fun x hxS ↦ ?_
    apply Set.mem_singleton_iff.mpr
    have hxb : x - b = 0 := by
      apply eq_zero_of_exp_mul_I_eq_one_along_zero (t := t) ht_zero ht_nonzero
      intro n
      have hxy : Complex.exp (x * t n * Complex.I) = Complex.exp (b * t n * Complex.I) := by
        simpa [BoundedContinuousFunction.innerProbChar_apply, Real.inner_apply, mul_assoc,
          mul_left_comm, mul_comm] using (hxS n).trans (hbS n).symm
      have hphase := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp hxy
      simpa only [Complex.ofReal_mul, Complex.ofReal_sub, sub_mul] using hphase
    exact sub_eq_zero.mp hxb
  have hbprob : μ ({b} : Set ℝ) = 1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_singleton b)).mp hsingleton_ae
  exact ⟨b, eq_diracMeasure_of_measure_singleton_eq_one hbprob⟩

/-- A real probability measure is the Dirac measure at zero if its characteristic function
equals `1` along a sequence of nonzero frequencies whose absolute values decrease to zero. -/
theorem eq_dirac_zero_of_charFun_eq_one_along_zero
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {t : ℕ → ℝ}
    (ht_antitone : Antitone fun n ↦ |t n|)
    (ht_zero : Tendsto (fun n ↦ |t n|) atTop (𝓝 0))
    (ht_nonzero : ∀ n, t n ≠ 0)
    (hφ_one : ∀ n, charFun μ (t n) = 1) :
    μ = Measure.dirac 0 := by
  have hφ_unit : ∀ n, ‖charFun μ (t n)‖ = 1 := by
    intro n
    simp [hφ_one n]
  obtain ⟨b, hb⟩ :=
    eq_dirac_of_norm_charFun_eq_one_along_zero ht_antitone ht_zero ht_nonzero hφ_unit
  have hb_zero : b = 0 := by
    apply eq_zero_of_exp_mul_I_eq_one_along_zero ht_zero ht_nonzero
    intro n
    have hdirac := hφ_one n
    rw [hb, charFun_dirac, Real.inner_apply, Complex.ofReal_mul] at hdirac
    exact hdirac
  simpa only [hb_zero] using hb

/-- A real law is lattice distributed when it is concentrated on some affine lattice `a + d ℤ`. -/
@[expose] def IsLatticeDistributed (μ : Measure ℝ) : Prop :=
  ∃ a d : ℝ, μ (Set.range fun n : ℤ ↦ a + (n : ℝ) * d) = 1

/-- If a probability law is concentrated on `a + d ℤ` and the phase of `u * d`
is `1`, its characteristic function at `u` equals the phase of `u * a`. -/
lemma charFun_eq_phase_of_affineIntLattice (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a d u : ℝ} (hμ : μ (Set.range fun n : ℤ ↦ a + (n : ℝ) * d) = 1)
    (hperiod : Complex.exp (u * d * Complex.I) = 1) :
    charFun μ u = Complex.exp (u * a * Complex.I) := by
  let s : Set ℝ := Set.range fun n : ℤ ↦ a + (n : ℝ) * d
  have hs_meas : MeasurableSet s := (Set.countable_range _).measurableSet
  have hs_ae : ∀ᵐ x ∂μ, x ∈ s := (mem_ae_iff_prob_eq_one hs_meas).mpr hμ
  -- The support assumption makes the oscillatory integrand almost surely constant.
  have hconst :
      (fun x : ℝ ↦ Complex.exp (u * x * Complex.I)) =ᵐ[μ]
        fun _ ↦ Complex.exp (u * a * Complex.I) := by
    filter_upwards [hs_ae] with x hx
    rcases hx with ⟨n, rfl⟩
    have hvalue :
        Complex.exp (u * (a + (n : ℝ) * d) * Complex.I) = Complex.exp (u * a * Complex.I) := by
      have hsplit :
          (u * (a + (n : ℝ) * d) : ℂ) * Complex.I =
            (u * a : ℂ) * Complex.I + (n : ℂ) * ((u * d : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul, hperiod]
      simp
    simpa using hvalue
  rw [charFun_apply_real]
  calc
    ∫ x, Complex.exp (u * x * Complex.I) ∂μ
        = ∫ x, Complex.exp (u * a * Complex.I) ∂μ := integral_congr_ae hconst
    _ = Complex.exp (u * a * Complex.I) := by simp

/-- If the modulus of a probability law's characteristic function is `1` at a nonzero
frequency `u`, the law is concentrated on an affine lattice of spacing `2 * π / u`. -/
lemma exists_affineIntLattice_of_norm_charFun_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ≠ 0) (hφ : ‖charFun μ u‖ = 1) :
    ∃ a : ℝ, μ (Set.range fun n : ℤ ↦ a + (n : ℝ) * (2 * Real.pi / u)) = 1 := by
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (charFun μ u)).mp hφ
  let s : Set ℝ := Set.range fun n : ℤ ↦ θ / u + (n : ℝ) * (2 * Real.pi / u)
  have hs_meas : MeasurableSet s := (Set.countable_range _).measurableSet
  -- Equality in the norm bound forces the integrand to have an almost sure constant phase.
  have hs_ae : ∀ᵐ x ∂μ, x ∈ s := by
    filter_upwards [ae_innerProbChar_eq_charFun_of_norm_eq_one u hφ] with x hx
    apply Complex.mem_affineIntLattice_of_exp_eq_phase hu
    simpa [BoundedContinuousFunction.innerProbChar_apply, Real.inner_apply, mul_comm x u,
      hθ] using hx
  exact ⟨θ / u, (mem_ae_iff_prob_eq_one hs_meas).mp hs_ae⟩

/-- A real zero-or-probability law is lattice distributed exactly when its characteristic
function has modulus `1` at some nonzero frequency. This includes the zero measure that
can arise from a pushforward of a map that is not almost everywhere measurable. -/
theorem isLatticeDistributed_iff_exists_ne_zero_norm_charFun_eq_one
    (μ : Measure ℝ) [IsZeroOrProbabilityMeasure μ] :
    IsLatticeDistributed μ ↔
      ∃ u : ℝ, u ≠ 0 ∧ ‖charFun μ u‖ = 1 := by
  -- Split the trivial zero-measure case from the genuine probability-law case.
  rcases eq_zero_or_isProbabilityMeasure (μ := μ) with rfl | hμ
  · simp [IsLatticeDistributed]
  have hprob [IsProbabilityMeasure μ] :
      IsLatticeDistributed μ ↔ ∃ u : ℝ, u ≠ 0 ∧ ‖charFun μ u‖ = 1 := by
    constructor
    · rintro ⟨a, d, hμlattice⟩
      by_cases hd : d = 0
      · -- When the lattice collapses to a singleton, frequency `1` already works.
        refine ⟨1, one_ne_zero, ?_⟩
        rw [charFun_eq_phase_of_affineIntLattice μ (u := 1) hμlattice (by simp [hd])]
        simpa using Complex.norm_exp_ofReal_mul_I a
      · -- Otherwise choose the frequency whose period is exactly the lattice spacing.
        refine ⟨2 * Real.pi / d, div_ne_zero (by positivity) hd, ?_⟩
        have hperiod : Complex.exp (((2 * Real.pi / d) * d : ℝ) * Complex.I) = 1 := by
          rw [div_mul_cancel₀ _ hd]
          simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
        have hchar := charFun_eq_phase_of_affineIntLattice μ (u := 2 * Real.pi / d)
          hμlattice (by simpa only [Complex.ofReal_mul] using hperiod)
        rw [hchar]
        simpa only [Complex.ofReal_mul] using Complex.norm_exp_ofReal_mul_I ((2 * Real.pi / d) * a)
    · rintro ⟨u, hu, hφ⟩
      -- Unit modulus at a nonzero frequency forces affine-lattice support.
      obtain ⟨a, ha⟩ := exists_affineIntLattice_of_norm_charFun_eq_one μ hu hφ
      exact ⟨a, 2 * Real.pi / u, ha⟩
  exact @hprob hμ

end MeasureTheory.Measure

open scoped BigOperators ComplexOrder

namespace BoundedContinuousFunction

/-- At each point of Euclidean space, the quadratic sum of the character difference kernel
is the conjugate of the phase sum at the negative frequencies times that phase sum. -/
lemma innerProbChar_quadraticSum_eq_star_mul_self {d n : ℕ}
    (x : EuclideanSpace ℝ (Fin d))
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℂ) :
    ∑ i, ∑ j, star (c i) * innerProbChar (t i - t j) x * c j =
      star (∑ i, c i * innerProbChar (-t i) x) * (∑ j, c j * innerProbChar (-t j) x) := by
  -- Proof comment: expand the product of the two phase sums and identify each kernel entry with
  -- the product of a conjugate phase and a phase.
  symm
  calc
    star (∑ i, c i * innerProbChar (-t i) x) * (∑ j, c j * innerProbChar (-t j) x)
        = ∑ i, ∑ j, star (c i * innerProbChar (-t i) x) * (c j * innerProbChar (-t j) x) := by
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [Finset.mul_sum]
    _ = ∑ i, ∑ j, star (c i) * innerProbChar (t i - t j) x * c j := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          refine Finset.sum_congr rfl ?_
          intro j hj
          have hstarExp :
              star (Complex.exp (↑(inner ℝ x (-t i)) * Complex.I)) =
                Complex.exp (↑(inner ℝ x (t i)) * Complex.I) := by
            simpa using (Complex.exp_conj (↑(inner ℝ x (-t i)) * Complex.I)).symm
          have hphase :
              star (innerProbChar (-t i) x) * innerProbChar (-t j) x =
                innerProbChar (t i - t j) x := by
            rw [innerProbChar_apply, innerProbChar_apply, innerProbChar_apply, hstarExp]
            rw [← Complex.exp_add]
            congr 1
            rw [sub_eq_add_neg, inner_add_right]
            rw [← add_mul]
            simp
          calc
            star (c i * innerProbChar (-t i) x) * (c j * innerProbChar (-t j) x)
                = (star (c i) * star (innerProbChar (-t i) x)) *
                    (c j * innerProbChar (-t j) x) := by
                    simp [star_mul, mul_left_comm, mul_comm]
            _ = star (c i) * (star (innerProbChar (-t i) x) * innerProbChar (-t j) x) * c j := by
                  ring
            _ = star (c i) * innerProbChar (t i - t j) x * c j := by
                  simpa [mul_assoc] using congrArg (fun z : ℂ ↦ star (c i) * z * c j) hphase

/-- The unit-modulus phase at the base frequency leaves the squared modulus of the character
increment unchanged. This squared modulus is twice one minus the real part of the character at
the difference frequency. -/
lemma normSq_shiftedChar_eq_two_mul_defect {d : ℕ}
    (s t x : EuclideanSpace ℝ (Fin d)) :
    Complex.normSq
        ((((BoundedContinuousFunction.innerProbChar (t - s) -
                BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin d)) (1 : ℂ)) *
              BoundedContinuousFunction.innerProbChar s) x : ℂ)) =
      2 * (1 - Complex.re (BoundedContinuousFunction.innerProbChar (t - s) x)) := by
  simp only [BoundedContinuousFunction.innerProbChar_apply,
    BoundedContinuousFunction.const_apply, BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.mul_apply]
  rw [Complex.normSq_mul]
  have hphase : Complex.normSq (Complex.exp (inner ℝ x s * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [hphase, mul_one, Complex.normSq_sub, Complex.normSq_one]
  have hkernel : Complex.normSq (Complex.exp (inner ℝ x (t - s) * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  rw [hkernel]
  simp
  ring

/-- At a fixed point `x` of Euclidean space, the oscillatory kernel is Lipschitz in the
frequency variable with constant `‖x‖`. -/
lemma dist_innerProbChar_le {d : ℕ} (t s x : EuclideanSpace ℝ (Fin d)) :
    dist (BoundedContinuousFunction.innerProbChar t x)
        (BoundedContinuousFunction.innerProbChar s x) ≤
      ‖x‖ * dist t s := by
  have hphase :
      Complex.exp (inner ℝ x t * Complex.I) - Complex.exp (inner ℝ x s * Complex.I) =
        (Complex.exp (inner ℝ x (t - s) * Complex.I) - 1) *
          Complex.exp (inner ℝ x s * Complex.I) := by
    have hmul :
        Complex.exp (inner ℝ x t * Complex.I) =
          Complex.exp (inner ℝ x (t - s) * Complex.I) * Complex.exp (inner ℝ x s * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [inner_sub_right]
      have hsub :
          (((inner ℝ x t - inner ℝ x s : ℝ) : ℂ)) =
            (inner ℝ x t : ℂ) - (inner ℝ x s : ℂ) := by
        norm_num
      rw [hsub, sub_mul]
      ring
    rw [hmul]
    ring
  -- Normalize the phase difference so the standard exponential bound applies.
  calc
    dist (BoundedContinuousFunction.innerProbChar t x) (BoundedContinuousFunction.innerProbChar s x)
      = ‖Complex.exp (inner ℝ x t * Complex.I) - Complex.exp (inner ℝ x s * Complex.I)‖ := by
          simp [BoundedContinuousFunction.innerProbChar_apply, dist_eq_norm]
    _ = ‖(Complex.exp (inner ℝ x (t - s) * Complex.I) - 1) *
          Complex.exp (inner ℝ x s * Complex.I)‖ := by
          rw [hphase]
    _ = ‖Complex.exp (inner ℝ x (t - s) * Complex.I) - 1‖ *
          ‖Complex.exp (inner ℝ x s * Complex.I)‖ := by
          rw [norm_mul]
    _ = ‖Complex.exp (inner ℝ x (t - s) * Complex.I) - 1‖ := by
          rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    _ ≤ ‖inner ℝ x (t - s)‖ := by
          simpa [mul_comm] using
            (Real.norm_exp_I_mul_ofReal_sub_one_le (x := inner ℝ x (t - s)))
    _ ≤ ‖x‖ * ‖t - s‖ := norm_inner_le_norm _ _
    _ = ‖x‖ * dist t s := by
          simp [dist_eq_norm]

end BoundedContinuousFunction

namespace MeasureTheory

open BoundedContinuousFunction
open scoped RealInnerProductSpace

/-- The phase-one set for the characteristic-function kernel at frequency `t`; equivalently, the
points `x` with `⟪x, t⟫ ∈ 2πℤ`. -/
@[expose] def charFunPeriodSet {E : Type*} [Inner ℝ E] (t : E) : Set E :=
  {x | Complex.exp (inner ℝ x t * Complex.I) = 1}

/-- Membership in `charFunPeriodSet t` means that the Fourier kernel `innerProbChar t`
takes the value `1`. -/
@[simp]
theorem mem_charFunPeriodSet_iff_innerProbChar_eq_one
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {t x : E} :
    x ∈ charFunPeriodSet t ↔ innerProbChar t x = 1 := by
  simp [charFunPeriodSet, innerProbChar_apply]

-- Proof sketch: apply `Complex.exp_eq_one_iff` to the purely imaginary number
-- `inner ℝ x t * Complex.I`, then compare real and imaginary parts.
/-- Membership in `charFunPeriodSet t` is equivalent to the phase `⟪x, t⟫` being an integral
multiple of `2π`. -/
theorem mem_charFunPeriodSet_iff_exists_int {E : Type*} [Inner ℝ E] {t x : E} :
    x ∈ charFunPeriodSet t ↔ ∃ z : ℤ, inner ℝ x t = (2 * Real.pi : ℝ) * z := by
  constructor
  · intro hx
    -- Convert the phase equation to the standard `2π i ℤ` normal form.
    change Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I) = 1 at hx
    obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp hx
    refine ⟨z, ?_⟩
    -- Comparing imaginary parts recovers the real phase condition.
    have hzIm := congrArg Complex.im hz
    simpa [mul_assoc, mul_left_comm, mul_comm] using hzIm
  · rintro ⟨z, hz⟩
    -- Rewrite the phase as an integral multiple of `2π i`.
    change Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I) = 1
    rw [hz]
    have hz' : ((((2 * Real.pi : ℝ) * z : ℝ) : ℂ) * Complex.I) =
        (z : ℂ) * (2 * Real.pi * Complex.I) := by
      simp [mul_left_comm, mul_comm]
    rw [hz']
    exact Complex.exp_int_mul_two_pi_mul_I z

-- Proof sketch: decompose `x` into its component orthogonal to `t` plus its projection onto the
-- line spanned by `t`. For `t ≠ 0`, the scalar coordinate along `t` is an integer multiple of
-- `2π / ‖t‖²` exactly when `x ∈ charFunPeriodSet t`.
/-- For `t ≠ 0`, the period set `charFunPeriodSet t` is the union of affine hyperplanes
orthogonal to `t`, translated by integer multiples of `((2π) / ‖t‖²) t`. -/
theorem charFunPeriodSet_eq_orthogonal_translate_set
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {t : E} (ht : t ≠ 0) :
    charFunPeriodSet t =
      {x | ∃ y : E, ∃ z : ℤ,
        inner ℝ y t = 0 ∧ x = y + z • (((2 * Real.pi) / ‖t‖ ^ 2) • t)} := by
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz⟩ := mem_charFunPeriodSet_iff_exists_int.mp hx
    have hnormsq : ‖t‖ ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)
    let y : E := x - ((inner ℝ x t) / ‖t‖ ^ 2) • t
    -- Remove the component of `x` in the `t`-direction.
    have hy : inner ℝ y t = 0 := by
      dsimp [y]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hnormsq]
      ring
    refine ⟨y, z, hy, ?_⟩
    have hproj : ((inner ℝ x t) / ‖t‖ ^ 2) • t = z • (((2 * Real.pi) / ‖t‖ ^ 2) • t) := by
      -- Rewrite the axial component as an integer multiple of the basic period vector.
      rw [hz]
      calc
        ((((2 * Real.pi : ℝ) * z) / ‖t‖ ^ 2) : ℝ) • t
            = (((z : ℝ) * ((2 * Real.pi : ℝ) / ‖t‖ ^ 2)) : ℝ) • t := by
                congr 1
                -- This is the scalar identity `(2π * z) / ‖t‖² = z * (2π / ‖t‖²)`.
                field_simp [hnormsq]
        _ = (z : ℝ) • (((2 * Real.pi : ℝ) / ‖t‖ ^ 2) • t) := by
              rw [smul_smul]
        _ = z • (((2 * Real.pi) / ‖t‖ ^ 2) • t) := by
              rw [Int.cast_smul_eq_zsmul ℝ]
    -- Reassemble `x` from its orthogonal and axial parts.
    have hxdecomp : x = y + ((inner ℝ x t) / ‖t‖ ^ 2) • t := by
      dsimp [y]
      abel
    calc
      x = y + ((inner ℝ x t) / ‖t‖ ^ 2) • t := hxdecomp
      _ = y + z • (((2 * Real.pi) / ‖t‖ ^ 2) • t) := by rw [hproj]
  · rintro ⟨y, z, hy, rfl⟩
    have hnormsq : ‖t‖ ^ 2 ≠ 0 := by
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr ht)
    -- Evaluate the phase on the orthogonal-plus-periodic decomposition.
    rw [mem_charFunPeriodSet_iff_exists_int]
    refine ⟨z, ?_⟩
    calc
      inner ℝ (y + z • (((2 * Real.pi) / ‖t‖ ^ 2) • t)) t
          = inner ℝ y t + inner ℝ (z • (((2 * Real.pi) / ‖t‖ ^ 2) • t)) t := by
              rw [inner_add_left]
      _ = inner ℝ (z • (((2 * Real.pi) / ‖t‖ ^ 2) • t)) t := by rw [hy, zero_add]
      _ = inner ℝ ((z : ℝ) • (((2 * Real.pi) / ‖t‖ ^ 2) • t)) t := by
              rw [Int.cast_smul_eq_zsmul ℝ]
      _ = (z : ℝ) * (((2 * Real.pi) / ‖t‖ ^ 2) * (‖t‖ ^ 2)) := by
              rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      _ = (2 * Real.pi : ℝ) * z := by
            field_simp [hnormsq]

section

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
variable {μ : Measure E} [IsProbabilityMeasure μ]

/-- If the characteristic function of a probability measure is `1` at frequency `t`, the phase
kernel `innerProbChar t` equals `1` almost everywhere. -/
lemma ae_innerProbChar_eq_one_of_charFun_eq_one {t : E}
    (hφ : charFun μ t = 1) :
    ∀ᵐ x ∂μ, innerProbChar t x = 1 := by
  have hnorm : ‖charFun μ t‖ = 1 := by rw [hφ, norm_one]
  simpa only [hφ] using ae_innerProbChar_eq_charFun_of_norm_eq_one t hnorm

-- Proof sketch: rewrite `charFun μ t = 1` as equality in the triangle inequality
-- for the unit-modulus integrand `x ↦ exp (i \langle x, t \rangle)`, deduce that this integrand
-- is `1` almost everywhere, and translate that condition to `x ∈ charFunPeriodSet t`.
/-- If the characteristic function of a probability measure is `1` at frequency `t`, the
phase-one set `charFunPeriodSet t` has full measure. -/
theorem measure_charFunPeriodSet_eq_one_of_charFun_eq_one [OpensMeasurableSpace E] {t : E}
    (hφ : charFun μ t = 1) :
    μ (charFunPeriodSet t) = 1 := by
  have hae : ∀ᵐ x ∂μ, x ∈ charFunPeriodSet t := by
    -- The almost-everywhere phase constraint is exactly membership in `H_t`.
    filter_upwards [ae_innerProbChar_eq_one_of_charFun_eq_one hφ] with x hx
    exact mem_charFunPeriodSet_iff_innerProbChar_eq_one.mpr hx
  have hmeas : MeasurableSet (charFunPeriodSet t) := by
    -- `H_t` is the preimage of the closed singleton `{1}` under a continuous phase map.
    change MeasurableSet {x | innerProbChar t x = (1 : ℂ)}
    exact (isClosed_eq (innerProbChar t).continuous continuous_const).measurableSet
  exact (mem_ae_iff_prob_eq_one hmeas).mp hae

-- Proof sketch: use the support statement above to see that `exp (i \langle x, t \rangle) = 1`
-- for `μ`-almost every `x`, then factor the integrand defining `charFun μ (t + s)`
-- as `exp (i \langle x, s \rangle) * exp (i \langle x, t \rangle)` and simplify almost
-- everywhere.
/-- If the characteristic function equals `1` at frequency `t`, then
it is periodic in the direction `t`, so `φ(t + s) = φ(s)` for every `s`. -/
theorem charFun_periodic_of_charFun_eq_one {t : E}
    (hφ : charFun μ t = 1) :
    Function.Periodic (charFun μ) t := by
  intro s
  rw [charFun_eq_integral_innerProbChar, charFun_eq_integral_innerProbChar]
  refine integral_congr_ae ?_
  filter_upwards [ae_innerProbChar_eq_one_of_charFun_eq_one hφ] with x hx
  have hxt : Complex.exp (inner ℝ x t * Complex.I) = 1 := by
    simpa [innerProbChar_apply] using hx
  have hphase :
      (((inner ℝ x (s + t) : ℝ) : ℂ) * Complex.I) =
        (((inner ℝ x s : ℝ) : ℂ) * Complex.I) + (((inner ℝ x t : ℝ) : ℂ) * Complex.I) := by
    simp [inner_add_right, add_mul]
  -- Factor the kernel at frequency `s + t`, then use the a.e. phase-one condition.
  calc
    innerProbChar (s + t) x =
        Complex.exp
          ((((inner ℝ x s : ℝ) : ℂ) * Complex.I) + (((inner ℝ x t : ℝ) : ℂ) * Complex.I)) := by
          rw [innerProbChar_apply, hphase]
    _ = Complex.exp (inner ℝ x s * Complex.I) * Complex.exp (inner ℝ x t * Complex.I) := by
          rw [Complex.exp_add]
    _ = Complex.exp (inner ℝ x s * Complex.I) := by rw [hxt, mul_one]
    _ = innerProbChar s x := by rw [innerProbChar_apply]

/-- If the characteristic function equals `1` at frequency `t`, then it is
periodic in the direction `t`, so `φ(t + s) = φ(s)` for every `s`. -/
theorem charFun_add_eq_of_charFun_eq_one {t : E}
    (hφ : charFun μ t = 1) (s : E) :
    charFun μ (t + s) = charFun μ s := by
  simpa [add_comm] using charFun_periodic_of_charFun_eq_one hφ s

end

/-- On a real inner product space, the characteristic function is the Fourier kernel integral
with the frequency `t` in the first argument of the inner product `⟪t, x⟫`. -/
lemma charFun_apply_comm {E : Type*} {mE : MeasurableSpace E}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure E} (t : E) :
    charFun μ t = ∫ x, Complex.exp (⟪t, x⟫ * Complex.I) ∂μ := by
  rw [charFun_apply]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [real_inner_comm t x]

/-- Every finite quadratic sum of the characteristic-function difference kernel of a finite
measure on Euclidean space is nonnegative in the complex order. It is the integral of the
pointwise squared norm of the coefficient-weighted phase sum at the negative frequencies. -/
lemma charFun_quadraticSum_nonneg {d n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (t : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * charFun μ (t i - t j) * c j := by
  let integrand : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x ↦ ∑ i, ∑ j, star (c i) * innerProbChar (t i - t j) x * c j
  have hterm :
      ∀ i j,
        Integrable (fun x ↦ star (c i) * innerProbChar (t i - t j) x * c j) μ := by
    intro i j
    -- Proof comment: each kernel summand is a bounded continuous character multiplied by constants.
    simpa [mul_assoc] using
      (((integrable μ (innerProbChar (t i - t j))).const_mul (star (c i))).mul_const (c j))
  have hkernel :
      ∑ i, ∑ j, star (c i) * charFun μ (t i - t j) * c j = ∫ x, integrand x ∂μ := by
    -- Proof comment: rewrite each characteristic-function entry as a bounded-character integral and
    -- exchange the finite sums with the integral.
    have hinnerSum :
        ∀ i : Fin n,
          Integrable (fun x ↦ ∑ j, star (c i) * innerProbChar (t i - t j) x * c j) μ := by
      intro i
      exact integrable_finsetSum _ (fun j _ ↦ hterm i j)
    calc
      ∑ i, ∑ j, star (c i) * charFun μ (t i - t j) * c j
          = ∑ i, ∑ j, ∫ x, star (c i) * innerProbChar (t i - t j) x * c j ∂μ := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              refine Finset.sum_congr rfl ?_
              intro j hj
              have hleft :
                  star (c i) * ∫ x, innerProbChar (t i - t j) x ∂μ =
                    ∫ x, star (c i) * innerProbChar (t i - t j) x ∂μ := by
                simpa using
                  (integral_const_mul (star (c i))
                    (fun x ↦ innerProbChar (t i - t j) x)).symm
              have hright :
                  (∫ x, star (c i) * innerProbChar (t i - t j) x ∂μ) * c j =
                    ∫ x, star (c i) * innerProbChar (t i - t j) x * c j ∂μ := by
                simpa [mul_assoc] using
                  (integral_mul_const (c j)
                    (fun x ↦ star (c i) * innerProbChar (t i - t j) x)).symm
              calc
                star (c i) * charFun μ (t i - t j) * c j
                    = (star (c i) * ∫ x, innerProbChar (t i - t j) x ∂μ) * c j := by
                        rw [charFun_eq_integral_innerProbChar]
                _ = (∫ x, star (c i) * innerProbChar (t i - t j) x ∂μ) * c j := by
                      rw [hleft]
                _ = ∫ x, star (c i) * innerProbChar (t i - t j) x * c j ∂μ := by
                      rw [hright]
      _ = ∑ i, ∫ x, ∑ j, star (c i) * innerProbChar (t i - t j) x * c j ∂μ := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            symm
            exact integral_finsetSum _ (fun j _ ↦ hterm i j)
      _ = ∫ x, integrand x ∂μ := by
            symm
            simp only [integrand]
            exact integral_finsetSum _ (fun i _ ↦ hinnerSum i)
  have hnonneg : 0 ≤ ∫ x, integrand x ∂μ := by
    -- Proof comment: the integrand is the pointwise square `star z * z`, hence nonnegative.
    refine integral_nonneg ?_
    intro x
    simp only [integrand]
    rw [innerProbChar_quadraticSum_eq_star_mul_self]
    simpa using star_mul_self_nonneg (∑ i, c i * innerProbChar (-t i) x)
  rw [hkernel]
  exact hnonneg

/-- The characteristic function of a finite measure on Euclidean space is positive
semidefinite, meaning that all of its finite difference-kernel matrices are positive semidefinite. -/
theorem charFun_isPositiveSemidefiniteFunction_of_isFiniteMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    IsPositiveSemidefiniteFunction (charFun μ) := by
  -- Apply the quadratic-sum criterion and use the nonnegative integral for each sum.
  rw [isPositiveSemidefiniteFunction_iff_quadratic_sum_nonneg]
  intro n t c
  exact charFun_quadraticSum_nonneg μ t c

/-- Every finite difference-kernel matrix of the characteristic function of a finite measure
on Euclidean space is positive semidefinite. -/
theorem charFun_posSemidef {d n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (t : Fin n → EuclideanSpace ℝ (Fin d)) :
    (Matrix.of fun i j ↦ charFun μ (t i - t j)).PosSemidef := by
  simpa [IsPositiveSemidefiniteFunction] using
    charFun_isPositiveSemidefiniteFunction_of_isFiniteMeasure μ n t

/-- A real random variable is lattice distributed when its law is lattice distributed. -/
@[expose] def IsLatticeDistributed {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measure.IsLatticeDistributed (P.map X)

/-- A real random variable is lattice distributed if and only if there exists a
nonzero frequency at which the modulus of its characteristic function is equal to `1`. -/
theorem isLatticeDistributed_iff_exists_ne_zero_norm_charFun_eq_one
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    IsLatticeDistributed P X ↔
      ∃ u : ℝ, u ≠ 0 ∧ ‖charFun (P.map X) u‖ = 1 := by
  simpa [IsLatticeDistributed] using
    Measure.isLatticeDistributed_iff_exists_ne_zero_norm_charFun_eq_one (P.map X)

/-- A measurable real random variable is almost surely constant if its characteristic function
has modulus `1` along a sequence of nonzero frequencies whose absolute values decrease to zero. -/
theorem ae_eq_const_of_norm_charFun_eq_one_along_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (t : ℕ → ℝ) (hX : Measurable X)
    (ht_antitone : Antitone fun n ↦ |t n|)
    (ht_zero : Tendsto (fun n ↦ |t n|) atTop (𝓝 0))
    (ht_nonzero : ∀ n, t n ≠ 0)
    (hφ_unit : ∀ n, ‖charFun (P.map X) (t n)‖ = 1) :
    ∃ b : ℝ, X =ᵐ[P] fun _ ↦ b := by
  obtain ⟨b, hb⟩ := @Measure.eq_dirac_of_norm_charFun_eq_one_along_zero
    (P.map X) (Measure.isProbabilityMeasure_map hX.aemeasurable) t
    ht_antitone ht_zero ht_nonzero hφ_unit
  refine ⟨b, ?_⟩
  have hsingleton : MeasurableSet {x : ℝ | x = b} := measurableSet_singleton b
  change ∀ᵐ ω ∂P, X ω = b
  rw [← ae_map_iff hX.aemeasurable hsingleton, hb, ae_dirac_iff hsingleton]

/-- A measurable real random variable is almost surely zero if its characteristic function
equals `1` along a sequence of nonzero frequencies whose absolute values decrease to zero. -/
theorem ae_eq_zero_of_charFun_eq_one_along_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (t : ℕ → ℝ) (hX : Measurable X)
    (ht_antitone : Antitone fun n ↦ |t n|)
    (ht_zero : Tendsto (fun n ↦ |t n|) atTop (𝓝 0))
    (ht_nonzero : ∀ n, t n ≠ 0)
    (hφ_one : ∀ n, charFun (P.map X) (t n) = 1) :
    X =ᵐ[P] fun _ ↦ 0 := by
  have hdirac := @Measure.eq_dirac_zero_of_charFun_eq_one_along_zero
    (P.map X) (Measure.isProbabilityMeasure_map hX.aemeasurable) t
    ht_antitone ht_zero ht_nonzero hφ_one
  have hsingleton : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton 0
  change ∀ᵐ ω ∂P, X ω = 0
  rw [← ae_map_iff hX.aemeasurable hsingleton, hdirac, ae_dirac_iff hsingleton]

open scoped ComplexConjugate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
variable {X : Ω → EuclideanSpace ℝ (Fin d)}

/-- For a measurable Euclidean-valued map under a finite measure, scaling acts on the
frequency and translation multiplies the characteristic function by its exponential phase. -/
theorem charFun_map_affine_eq [IsFiniteMeasure P] (hX : Measurable X) (a : ℝ)
    (b t : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map (fun ω ↦ a • X ω + b)) t =
      charFun (P.map X) (a • t) * Complex.exp (inner ℝ b t * Complex.I) := by
  have hmap :
      P.map (fun ω ↦ a • X ω + b) = (P.map (fun ω ↦ a • X ω)).map (· + b) := by
    rw [show (fun ω ↦ a • X ω + b) = (· + b) ∘ fun ω ↦ a • X ω from rfl, ← Measure.map_map]
    all_goals fun_prop
  rw [hmap, charFun_map_add_const, charFun_map_smul_comp hX.aemeasurable]

/-- The characteristic function of the sum under an `n`-fold product of a real finite
measure is the `n`th power of the characteristic function of its common marginal. -/
lemma charFun_map_sum_pi_const (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) (t : ℝ) :
    charFun ((Measure.pi fun (_ : Fin n) ↦ μ).map fun x ↦ ∑ i, x i) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [Measure.map_const, charFun_apply]
  | succ n ih =>
    rw [pow_succ', ← ih, ← charFun_conv]
    congr 1
    have h := (measurePreserving_piFinSuccAbove (fun (_ : Fin (n + 1)) ↦ μ) 0).map_eq
    nth_rw 2 [← μ.map_id]
    rw [Measure.conv, Measure.map_prod_map, ← h, Measure.map_map, Measure.map_map]
    · congr 1 with x
      apply Fin.sum_univ_succ
    all_goals { fun_prop }

/-- The characteristic function of a real measure pushed forward by `x ↦ a * x + d`
is the original characteristic function at frequency `a * t` times the translation phase. -/
theorem charFun_map_affine (μ : Measure ℝ) (a d t : ℝ) :
    charFun (μ.map (fun x : ℝ ↦ a * x + d)) t =
      charFun μ (a * t) * Complex.exp (d * t * Complex.I) := by
  have hmap : μ.map (fun x : ℝ ↦ a * x + d) =
      (μ.map (fun x : ℝ ↦ a * x)).map (fun y ↦ y + d) := by
    exact (Measure.map_map (g := fun y : ℝ ↦ y + d)
      (f := fun x : ℝ ↦ a * x) (by fun_prop) (by fun_prop)).symm
  rw [hmap, charFun_map_add_const, charFun_map_mul, Real.inner_apply, Complex.ofReal_mul]

/-- Under a finite measure, a measurable Euclidean-valued map has the same law as its
negation exactly when its characteristic function is real at every frequency. -/
theorem map_eq_map_neg_iff_charFun_real [IsFiniteMeasure P] (hX : Measurable X) :
    P.map X = P.map (fun ω ↦ -X ω) ↔
      ∀ t : EuclideanSpace ℝ (Fin d), Complex.im (charFun (P.map X) t) = 0 := by
  have hmap_neg (t : EuclideanSpace ℝ (Fin d)) :
      charFun (P.map (fun ω ↦ -X ω)) t = charFun (P.map X) (-t) := by
    simpa using
      (show charFun (P.map (fun ω ↦ (-1 : ℝ) • X ω)) t = charFun (P.map X) ((-1 : ℝ) • t) from
        charFun_map_smul_comp hX.aemeasurable (-1) t)
  constructor
  · intro hμ t
    have hconj : conj (charFun (P.map X) t) = charFun (P.map X) t := by
      calc
        conj (charFun (P.map X) t) = charFun (P.map X) (-t) := by
          exact (charFun_neg t).symm
        _ = charFun (P.map (fun ω ↦ -X ω)) t := by
          symm
          exact hmap_neg t
        _ = charFun (P.map X) t := by rw [hμ]
    exact Complex.conj_eq_iff_im.mp hconj
  · intro hreal
    apply Measure.ext_of_charFun
    funext t
    calc
      charFun (P.map X) t = conj (charFun (P.map X) t) := by
        exact (Complex.conj_eq_iff_im.mpr (hreal t)).symm
      _ = charFun (P.map X) (-t) := by
        exact (charFun_neg t).symm
      _ = charFun (P.map (fun ω ↦ -X ω)) t := by
        symm
        exact hmap_neg t

/-- For a probability measure on a real inner product space with measurable opens, doubling
the frequency increases the defect of the real part of its characteristic function from one
by at most a factor of four. -/
theorem Measure.one_sub_re_charFun_two_smul_le_four_mul
    {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] (t : E) :
    1 - (charFun μ ((2 : ℝ) • t)).re ≤ 4 * (1 - (charFun μ t).re) := by
  have hkernel (s : E) :
      Integrable (BoundedContinuousFunction.innerProbChar s) μ :=
    BoundedContinuousFunction.integrable μ _
  have hcos (s : E) :
      Integrable (fun x ↦ Real.cos (inner ℝ x s)) μ := by
    simpa [BoundedContinuousFunction.innerProbChar_apply, Complex.exp_ofReal_mul_I_re] using
      (hkernel s).re
  have hdefect (s : E) :
      1 - (charFun μ s).re = ∫ x, 1 - Real.cos (inner ℝ x s) ∂μ := by
    have hre := integral_re (hkernel s)
    simp only [RCLike.re_eq_complex_re] at hre
    rw [integral_sub (integrable_const 1) (hcos s), charFun_eq_integral_innerProbChar, ← hre]
    simp [BoundedContinuousFunction.innerProbChar_apply, Complex.exp_ofReal_mul_I_re]
  rw [hdefect, hdefect, ← integral_const_mul]
  apply integral_mono ((integrable_const 1).sub (hcos _))
    (((integrable_const 1).sub (hcos t)).const_mul 4)
  intro x
  change 1 - Real.cos (inner ℝ x ((2 : ℝ) • t)) ≤ 4 * (1 - Real.cos (inner ℝ x t))
  rw [real_inner_smul_right, Real.cos_two_mul]
  nlinarith [sq_nonneg (Real.cos (inner ℝ x t) - 1)]

/-- At the dyadic frequency `2^n * t`, the real-part defect of a probability measure’s
characteristic function is at most `4^n` times its defect at `t`. -/
theorem Measure.one_sub_re_charFun_dyadic_le
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ) (t : ℝ) :
    1 - Complex.re (charFun ν (((2 ^ n : ℕ) : ℝ) * t)) ≤
      (4 : ℝ) ^ n * (1 - Complex.re (charFun ν t)) := by
  induction n with
  | zero =>
      -- Proof comment: the zeroth dyadic scale is the original frequency.
      simp
  | succ n ihn =>
      -- Proof comment: apply the one-step doubling inequality at the already scaled frequency.
      calc
        1 - Complex.re (charFun ν (((2 ^ (n + 1) : ℕ) : ℝ) * t))
            = 1 - Complex.re (charFun ν (2 * (((2 ^ n : ℕ) : ℝ) * t))) := by
                norm_num [pow_succ, mul_assoc, mul_left_comm, mul_comm]
        _ ≤ 4 * (1 - Complex.re (charFun ν (((2 ^ n : ℕ) : ℝ) * t))) := by
              simpa only [smul_eq_mul] using
                Measure.one_sub_re_charFun_two_smul_le_four_mul (μ := ν) (((2 ^ n : ℕ) : ℝ) * t)
        _ ≤ 4 * ((4 : ℝ) ^ n * (1 - Complex.re (charFun ν t))) := by
              exact mul_le_mul_of_nonneg_left ihn (by positivity)
        _ = (4 : ℝ) ^ (n + 1) * (1 - Complex.re (charFun ν t)) := by
              ring

/-- A real probability law is the Dirac mass at zero if its characteristic-function
defect near zero is bounded in norm by `C * |t|^β` for some `β > 2`. -/
theorem ProbabilityMeasure.eq_dirac_zero_of_charFun_flat
    {ν : ProbabilityMeasure ℝ} {β : ℝ}
    (hβ : 2 < β)
    (hflat :
      ∃ C > 0, ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        ‖charFun (ν : Measure ℝ) t - 1‖ ≤ C * Real.rpow |t| β) :
    (ν : Measure ℝ) = Measure.dirac 0 := by
  rcases hflat with ⟨C, hC, δ, hδ, hflat⟩
  let freq : ℕ → ℝ := fun n ↦ δ / (((2 ^ (n + 1) : ℕ) : ℝ))
  have hfreq_pos : ∀ n : ℕ, 0 < freq n := by
    intro n
    dsimp [freq]
    positivity
  have hfreq_lt : ∀ n : ℕ, |freq n| < δ := by
    intro n
    have hden_pos : 0 < (((2 ^ (n + 1) : ℕ) : ℝ)) := by positivity
    have hden_gt : (1 : ℝ) < (((2 ^ (n + 1) : ℕ) : ℝ)) := by
      exact_mod_cast
        (Nat.one_lt_pow (Nat.succ_ne_zero n) (show 1 < 2 by decide))
    rw [abs_of_pos (hfreq_pos n)]
    have hmul : δ < δ * (((2 ^ (n + 1) : ℕ) : ℝ)) := by
      simpa [one_mul, mul_assoc, mul_left_comm, mul_comm] using
        (mul_lt_mul_of_pos_left hden_gt hδ)
    exact (div_lt_iff₀ hden_pos).2 hmul
  have hφ_one : ∀ n : ℕ, charFun (ν : Measure ℝ) (freq n) = 1 := by
    intro n
    have hdefect_nonneg : 0 ≤ 1 - Complex.re (charFun (ν : Measure ℝ) (freq n)) := by
      have hnorm : ‖charFun (ν : Measure ℝ) (freq n)‖ ≤ 1 :=
        MeasureTheory.norm_charFun_le_one (μ := (ν : Measure ℝ)) (freq n)
      exact sub_nonneg.mpr ((Complex.re_le_norm _).trans hnorm)
    have hbound_m :
        ∀ m : ℕ,
          1 - Complex.re (charFun (ν : Measure ℝ) (freq n)) ≤
            C * Real.rpow |freq n| β * ((2 : ℝ) ^ (2 - β)) ^ m := by
      intro m
      have hscale :=
        Measure.one_sub_re_charFun_dyadic_le
          (ν := (ν : Measure ℝ)) m (freq (n + m))
      have hsmall := hflat (freq (n + m)) (hfreq_lt (n + m))
      have hnorm_re :
          1 - Complex.re (charFun (ν : Measure ℝ) (freq (n + m))) ≤
            ‖charFun (ν : Measure ℝ) (freq (n + m)) - 1‖ := by
        have hreal :
            1 - Complex.re (charFun (ν : Measure ℝ) (freq (n + m))) ≤
              ‖1 - charFun (ν : Measure ℝ) (freq (n + m))‖ := by
          simpa using (Complex.re_le_norm (1 - charFun (ν : Measure ℝ) (freq (n + m))))
        simpa [norm_sub_rev] using hreal
      have hfreq_scale :
          (((2 ^ m : ℕ) : ℝ) * freq (n + m)) = freq n := by
        dsimp [freq]
        rw [show (((2 ^ (n + m + 1) : ℕ) : ℝ)) =
            (((2 ^ m : ℕ) : ℝ)) * (((2 ^ (n + 1) : ℕ) : ℝ)) by
              norm_num [pow_add, pow_succ, mul_assoc, mul_left_comm, mul_comm]]
        field_simp
      calc
        1 - Complex.re (charFun (ν : Measure ℝ) (freq n))
            = 1 - Complex.re (charFun (ν : Measure ℝ) ((((2 ^ m : ℕ) : ℝ) * freq (n + m)))) := by
                rw [hfreq_scale]
        _ ≤ (4 : ℝ) ^ m *
              (1 - Complex.re (charFun (ν : Measure ℝ) (freq (n + m)))) := by
              simpa using hscale
        _ ≤ (4 : ℝ) ^ m * ‖charFun (ν : Measure ℝ) (freq (n + m)) - 1‖ := by
              gcongr
        _ ≤ (4 : ℝ) ^ m * (C * Real.rpow |freq (n + m)| β) := by
              gcongr
        _ = C * Real.rpow |freq n| β * ((2 : ℝ) ^ (2 - β)) ^ m := by
              have htwo_pos : 0 < (((2 ^ m : ℕ) : ℝ)) := by positivity
              have habs_scale :
                  |freq (n + m)| = |freq n| / (((2 ^ m : ℕ) : ℝ)) := by
                rw [abs_of_pos (hfreq_pos (n + m)), abs_of_pos (hfreq_pos n)]
                exact (eq_div_iff htwo_pos.ne').2 (by simpa [mul_comm] using hfreq_scale)
              have hdiv_rpow :
                  Real.rpow (|freq n| / (((2 ^ m : ℕ) : ℝ))) β =
                    Real.rpow |freq n| β / Real.rpow (((2 ^ m : ℕ) : ℝ)) β := by
                simpa using
                  (Real.div_rpow
                    (abs_nonneg (freq n))
                    (show 0 ≤ (((2 ^ m : ℕ) : ℝ)) by positivity) β)
              rw [habs_scale, hdiv_rpow]
              rw [div_eq_mul_inv]
              have hden :
                  (Real.rpow (((2 ^ m : ℕ) : ℝ)) β)⁻¹ = (((2 : ℝ) ^ (-β)) ^ m) := by
                calc
                  (Real.rpow (((2 ^ m : ℕ) : ℝ)) β)⁻¹
                      = (((2 : ℝ) ^ m).rpow β)⁻¹ := by
                          rw [show (((2 ^ m : ℕ) : ℝ)) = (2 : ℝ) ^ m by exact_mod_cast rfl]
                  _ = ((2 : ℝ) ^ (β * (m : ℝ)))⁻¹ := by
                        apply congrArg Inv.inv
                        calc
                          ((2 : ℝ) ^ m).rpow β = (2 : ℝ) ^ ((m : ℝ) * β) := by
                            simpa using
                              (Real.rpow_natCast_mul (show 0 ≤ (2 : ℝ) by positivity) m β).symm
                          _ = (2 : ℝ) ^ (β * (m : ℝ)) := by
                            congr 1
                            ring
                  _ = (((2 : ℝ) ^ β) ^ m)⁻¹ := by
                        rw [Real.rpow_mul_natCast (by positivity)]
                  _ = (((2 : ℝ) ^ β)⁻¹) ^ m := by rw [inv_pow]
                  _ = (((2 : ℝ) ^ (-β)) ^ m) := by
                        rw [Real.rpow_neg (show 0 ≤ (2 : ℝ) by positivity)]
              rw [hden]
              calc
                (4 : ℝ) ^ m * (C * (Real.rpow |freq n| β * (((2 : ℝ) ^ (-β)) ^ m)))
                    = C * Real.rpow |freq n| β *
                        ((4 : ℝ) ^ m * (((2 : ℝ) ^ (-β)) ^ m)) := by ring
                _ = C * Real.rpow |freq n| β * (((2 : ℝ) ^ (2 - β)) ^ m) := by
                      congr 1
                      calc
                        (4 : ℝ) ^ m * (((2 : ℝ) ^ (-β)) ^ m)
                            = ((((2 : ℝ) ^ (2 : ℝ)) * ((2 : ℝ) ^ (-β))) ^ m) := by
                                rw [show (4 : ℝ) ^ m = (((2 : ℝ) ^ (2 : ℝ)) ^ m) by norm_num,
                                  ← mul_pow]
                        _ = (((2 : ℝ) ^ ((2 : ℝ) + (-β))) ^ m) := by
                              congr 1
                              rw [← Real.rpow_add (by positivity)]
                        _ = (((2 : ℝ) ^ (2 - β)) ^ m) := by
                              simp [sub_eq_add_neg]
    have hq_lt : (2 : ℝ) ^ (2 - β) < 1 := by
      have hneg : 2 - β < 0 := by linarith
      simpa using
        (Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 2 by norm_num) hneg)
    have hq_nonneg : 0 ≤ (2 : ℝ) ^ (2 - β) := by positivity
    have hlimit :
        Tendsto (fun m : ℕ ↦
          C * Real.rpow |freq n| β * ((2 : ℝ) ^ (2 - β)) ^ m) atTop (𝓝 0) := by
      have hpow :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt
      simpa [zero_mul] using Tendsto.const_mul (C * Real.rpow |freq n| β) hpow
    have hdefect_le_zero :
        1 - Complex.re (charFun (ν : Measure ℝ) (freq n)) ≤ 0 := by
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
        (Filter.Eventually.of_forall hbound_m)
    have hdefect_zero :
        1 - Complex.re (charFun (ν : Measure ℝ) (freq n)) = 0 :=
      le_antisymm hdefect_le_zero hdefect_nonneg
    have hre_one : Complex.re (charFun (ν : Measure ℝ) (freq n)) = 1 := by
      linarith
    have hnorm_le : ‖charFun (ν : Measure ℝ) (freq n)‖ ≤ 1 :=
      MeasureTheory.norm_charFun_le_one (μ := (ν : Measure ℝ)) (freq n)
    have hnorm_eq : ‖charFun (ν : Measure ℝ) (freq n)‖ = 1 := by
      have hnorm_ge : 1 ≤ ‖charFun (ν : Measure ℝ) (freq n)‖ := by
        have hreal_le := Complex.re_le_norm (charFun (ν : Measure ℝ) (freq n))
        linarith
      exact le_antisymm hnorm_le hnorm_ge
    have him_zero : Complex.im (charFun (ν : Measure ℝ) (freq n)) = 0 := by
      have hre_abs :
          |Complex.re (charFun (ν : Measure ℝ) (freq n))| =
            ‖charFun (ν : Measure ℝ) (freq n)‖ := by
        rw [hre_one, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), hnorm_eq]
      exact Complex.abs_re_eq_norm.mp hre_abs
    apply Complex.ext
    · exact hre_one
    · exact him_zero
  have hfreq_antitone : Antitone fun n ↦ |freq n| := by
    intro m n hmn
    have hden_pos_m : 0 < (((2 ^ (m + 1) : ℕ) : ℝ)) := by positivity
    have hden_le :
        (((2 ^ (m + 1) : ℕ) : ℝ)) ≤ (((2 ^ (n + 1) : ℕ) : ℝ)) := by
      exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide) (Nat.succ_le_succ hmn)
    dsimp
    rw [abs_of_pos (hfreq_pos n), abs_of_pos (hfreq_pos m)]
    exact div_le_div_of_nonneg_left (by linarith) hden_pos_m hden_le
  have hfreq_zero : Tendsto (fun n ↦ |freq n|) atTop (𝓝 0) := by
    have hpow_base : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)
    have hpow :
        Tendsto (fun n : ℕ ↦ (((2 ^ (n + 1) : ℕ) : ℝ))) atTop atTop := by
      have hpow_mul : Tendsto (fun n : ℕ ↦ 2 * (2 : ℝ) ^ n) atTop atTop :=
        Tendsto.const_mul_atTop (show (0 : ℝ) < 2 by norm_num) hpow_base
      convert hpow_mul using 1
      ext n
      norm_num [pow_succ, mul_assoc, mul_left_comm, mul_comm]
    have hdiv : Tendsto freq atTop (𝓝 0) := by
      dsimp [freq]
      simpa [div_eq_mul_inv] using Tendsto.const_mul δ (tendsto_inv_atTop_zero.comp hpow)
    have habs_eq : (fun n ↦ |freq n|) = freq := by
      funext n
      exact abs_of_pos (hfreq_pos n)
    simpa [habs_eq] using hdiv
  have hfreq_nonzero : ∀ n : ℕ, freq n ≠ 0 := by
    intro n
    exact ne_of_gt (hfreq_pos n)
  exact Measure.eq_dirac_zero_of_charFun_eq_one_along_zero
    hfreq_antitone hfreq_zero hfreq_nonzero hφ_one

/-- For a measurable Euclidean-valued random variable under a probability measure,
doubling the frequency increases the real-part defect by at most a factor of four. -/
theorem one_sub_re_charFun_two_smul_le_four_mul [IsProbabilityMeasure P] (hX : Measurable X)
    (t : EuclideanSpace ℝ (Fin d)) :
    1 - Complex.re (charFun (P.map X) ((2 : ℝ) • t)) ≤
      4 * (1 - Complex.re (charFun (P.map X) t)) := by
  exact @Measure.one_sub_re_charFun_two_smul_le_four_mul _ _ _ _ _ (P.map X)
    (Measure.isProbabilityMeasure_map hX.aemeasurable) t

/-- For a finite measure on Euclidean space, the increment of its characteristic function is
the integral of the pointwise increment of the oscillatory kernel. -/
lemma charFun_sub_eq_integral_innerProbChar_sub
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    (t s : EuclideanSpace ℝ (Fin d)) :
    charFun μ t - charFun μ s =
      ∫ x, ((BoundedContinuousFunction.innerProbChar t x : ℂ) -
        BoundedContinuousFunction.innerProbChar s x) ∂μ := by
  -- Rewrite the difference of characteristic functions as one integral difference.
  rw [charFun_eq_integral_innerProbChar, charFun_eq_integral_innerProbChar,
    ← integral_sub (BoundedContinuousFunction.integrable μ _)
      (BoundedContinuousFunction.integrable μ _)]

/-- For a probability measure on Euclidean space, the characteristic-function increment is the
integral of the character increment at the difference frequency times the phase at the base
frequency. -/
lemma charFun_sub_eq_integral_shiftedChar {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (s t : EuclideanSpace ℝ (Fin d)) :
    charFun μ t - charFun μ s =
      ∫ x,
        (((BoundedContinuousFunction.innerProbChar (t - s) -
              BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin d)) (1 : ℂ)) *
            BoundedContinuousFunction.innerProbChar s) x : ℂ) ∂μ := by
  rw [charFun_eq_integral_innerProbChar, charFun_eq_integral_innerProbChar,
    ← integral_sub (BoundedContinuousFunction.integrable μ _)
      (BoundedContinuousFunction.integrable μ _)]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun x => ?_
  calc
    (BoundedContinuousFunction.innerProbChar t x : ℂ) -
        BoundedContinuousFunction.innerProbChar s x
      = Complex.exp (inner ℝ x t * Complex.I) - Complex.exp (inner ℝ x s * Complex.I) := by
          simp [BoundedContinuousFunction.innerProbChar_apply]
    _ = (((BoundedContinuousFunction.innerProbChar (t - s) -
            BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin d)) (1 : ℂ)) *
          BoundedContinuousFunction.innerProbChar s) x : ℂ) := by
          simp only [BoundedContinuousFunction.innerProbChar_apply,
            BoundedContinuousFunction.const_apply, BoundedContinuousFunction.sub_apply,
            BoundedContinuousFunction.mul_apply]
          rw [sub_mul]
          have hphase :
              Complex.exp (inner ℝ x (t - s) * Complex.I) *
                  Complex.exp (inner ℝ x s * Complex.I) =
                Complex.exp (inner ℝ x t * Complex.I) := by
            rw [← Complex.exp_add]
            congr 1
            rw [inner_sub_right]
            have hsub :
                (((inner ℝ x t - inner ℝ x s : ℝ) : ℂ)) =
                  (inner ℝ x t : ℂ) - (inner ℝ x s : ℂ) := by
              norm_num
            rw [hsub, sub_mul]
            ring
          rw [hphase, one_mul]

/-- For a probability measure on Euclidean space, integrating the real part of the Fourier
character gives the real part of the characteristic function at the same frequency. -/
lemma integral_re_innerProbChar_eq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℝ (Fin d)) :
    ∫ x, Complex.re (BoundedContinuousFunction.innerProbChar u x) ∂μ =
      Complex.re (charFun μ u) := by
  have hint : Integrable (BoundedContinuousFunction.innerProbChar u) μ :=
    BoundedContinuousFunction.integrable μ _
  -- Move `Complex.re` through the integral and then read the result as `charFun`.
  rw [charFun_eq_integral_innerProbChar]
  simpa only [RCLike.re_to_complex] using integral_re hint

/-- For a probability measure on Euclidean space, the squared modulus of the increment of the
characteristic function is bounded by twice the real-part defect at the difference frequency. -/
theorem normSq_charFun_sub_le_two_mul_defect {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (s t : EuclideanSpace ℝ (Fin d)) :
    Complex.normSq (charFun μ t - charFun μ s) ≤
      2 * (1 - Complex.re (charFun μ (t - s))) := by
  let incrementKernel : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ :=
    (BoundedContinuousFunction.innerProbChar (t - s) -
        BoundedContinuousFunction.const (EuclideanSpace ℝ (Fin d)) (1 : ℂ)) *
      BoundedContinuousFunction.innerProbChar s
  have hre :
      Integrable (fun x ↦ Complex.re (BoundedContinuousFunction.innerProbChar (t - s) x)) μ := by
    simpa only [RCLike.re_to_complex] using
      (BoundedContinuousFunction.integrable μ
        (BoundedContinuousFunction.innerProbChar (t - s))).re
  -- Apply Cauchy–Schwarz in `L²(μ)` to the shifted character kernel.
  calc
    Complex.normSq (charFun μ t - charFun μ s)
      = Complex.normSq (∫ x, incrementKernel x ∂μ) := by
          rw [charFun_sub_eq_integral_shiftedChar]
    _ ≤ ∫ x, Complex.normSq (incrementKernel x) ∂μ := by
          exact normSq_integral_le_integral_normSq μ incrementKernel
    _ = ∫ x, 2 * (1 - Complex.re (BoundedContinuousFunction.innerProbChar (t - s) x)) ∂μ := by
          -- Normalize the pointwise squared modulus of the shifted kernel.
          refine integral_congr_ae <| Filter.Eventually.of_forall fun x => ?_
          simpa [incrementKernel] using
            BoundedContinuousFunction.normSq_shiftedChar_eq_two_mul_defect (s := s) (t := t) (x := x)
    _ = 2 * (1 - Complex.re (charFun μ (t - s))) := by
          -- Integrate the normalized identity and translate it back to `charFun`.
          rw [integral_const_mul]
          congr 1
          calc
            ∫ x, (1 - Complex.re (BoundedContinuousFunction.innerProbChar (t - s) x)) ∂μ
              = ∫ x, (1 : ℝ) ∂μ -
                  ∫ x, Complex.re (BoundedContinuousFunction.innerProbChar (t - s) x) ∂μ := by
                    rw [← integral_sub (integrable_const 1) hre]
            _ = 1 - Complex.re (charFun μ (t - s)) := by
                  rw [integral_re_innerProbChar_eq]
                  simp

/-- The characteristic functions of a tight family of probability measures on Euclidean space
are uniformly equicontinuous on the whole frequency space. -/
-- Tightness supplies a common compact set carrying almost all mass for every law.
-- The kernel's Lipschitz bound on that set and its uniform bound on the complement
-- give a common modulus after integrating the kernel increment.
theorem uniformEquicontinuous_charFun_of_isTight
    (ℱ : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d))))
    (hℱ : IsTightMeasureSet ((↑) '' ℱ : Set (Measure (EuclideanSpace ℝ (Fin d))))) :
    (charFun '' ((↑) '' ℱ : Set (Measure (EuclideanSpace ℝ (Fin d))))).UniformEquicontinuous := by
  let F : ℱ → EuclideanSpace ℝ (Fin d) → ℂ := fun μ ↦
    charFun (μ.val : Measure (EuclideanSpace ℝ (Fin d)))
  have hrange : Set.range F = charFun '' ((↑) '' ℱ : Set (Measure (EuclideanSpace ℝ (Fin d)))) :=
    (Set.range_domRestrict (fun μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) ↦
      charFun (μ : Measure (EuclideanSpace ℝ (Fin d)))) ℱ).trans (Set.image_image _ _ _).symm
  rw [← hrange]
  change UniformEquicontinuous ((↑) : Set.range F → EuclideanSpace ℝ (Fin d) → ℂ)
  rw [← uniformEquicontinuous_iff_range]
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨K, hKcompact, hKtail⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hℱ)
      (ENNReal.ofReal (ε / 4)) (by positivity)
  have hKmeas : MeasurableSet K := hKcompact.isClosed.measurableSet
  obtain ⟨R, hRpos, hRsub⟩ :=
    hKcompact.isBounded.subset_closedBall_lt 0 (0 : EuclideanSpace ℝ (Fin d))
  let δ : ℝ := ε / (4 * R)
  have hδpos : 0 < δ := by
    dsimp [δ]
    positivity
  refine ⟨δ, hδpos, ?_⟩
  intro t s hts μ
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := μ.val
  let g : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℂ :=
    BoundedContinuousFunction.innerProbChar t - BoundedContinuousFunction.innerProbChar s
  have hν_mem : ν ∈ ((↑) '' ℱ : Set (Measure (EuclideanSpace ℝ (Fin d)))) := by
    exact ⟨(μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))), μ.property, rfl⟩
  have htail_real : ν.real Kᶜ ≤ ε / 4 := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    simpa [ν] using hKtail ν hν_mem
  have hRδ : R * δ = ε / 4 := by
    dsimp [δ]
    field_simp [hRpos.ne']
  have hgK : Integrable g (ν.restrict K) := g.integrable _
  have hgKc : Integrable g (ν.restrict Kᶜ) := g.integrable _
  have hboundK :
      ∀ᵐ x ∂(ν.restrict K), ‖g x‖ ≤ R * dist t s := by
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    have hxR : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hRsub hx
    -- On the tight compact set, the oscillatory kernel shares a uniform Lipschitz bound.
    calc
      ‖g x‖ =
          dist (BoundedContinuousFunction.innerProbChar t x)
            (BoundedContinuousFunction.innerProbChar s x) := by
            simp [g, dist_eq_norm]
      _ ≤ ‖x‖ * dist t s := BoundedContinuousFunction.dist_innerProbChar_le t s x
      _ ≤ R * dist t s := by
            exact mul_le_mul_of_nonneg_right hxR dist_nonneg
  have hboundKc :
      ∀ᵐ x ∂(ν.restrict Kᶜ), ‖g x‖ ≤ 2 := by
    refine Filter.Eventually.of_forall fun x => ?_
    -- Outside the compact set, we only use the trivial bound `|e^{iθ} - e^{iφ}| ≤ 2`.
    calc
      ‖g x‖ =
          ‖(BoundedContinuousFunction.innerProbChar t x : ℂ) -
            BoundedContinuousFunction.innerProbChar s x‖ := by
            simp [g]
      _ ≤ ‖BoundedContinuousFunction.innerProbChar t x‖ +
            ‖BoundedContinuousFunction.innerProbChar s x‖ := by
            exact norm_sub_le _ _
      _ = 2 := by
            norm_num [BoundedContinuousFunction.innerProbChar_apply, Complex.norm_exp_ofReal_mul_I]
  have hmeasureK_le_one : (ν.restrict K).real Set.univ ≤ 1 := by
    simpa using (MeasureTheory.measureReal_le_one (μ := ν) (s := K))
  have hIntK :
      ‖∫ x, g x ∂(ν.restrict K)‖ ≤ R * dist t s := by
    calc
      ‖∫ x, g x ∂(ν.restrict K)‖ ≤
          (R * dist t s) * (ν.restrict K).real Set.univ := by
            exact norm_integral_le_of_norm_le_const hboundK
      _ ≤ (R * dist t s) * 1 := by
            exact mul_le_mul_of_nonneg_left hmeasureK_le_one (by positivity)
      _ = R * dist t s := by ring
  have hIntKc :
      ‖∫ x, g x ∂(ν.restrict Kᶜ)‖ ≤ 2 * ν.real Kᶜ := by
    calc
      ‖∫ x, g x ∂(ν.restrict Kᶜ)‖ ≤ 2 * (ν.restrict Kᶜ).real Set.univ := by
            exact norm_integral_le_of_norm_le_const hboundKc
      _ = 2 * ν.real Kᶜ := by
            simp
  have hfirst : R * dist t s < ε / 4 := by
    have hmul : R * dist t s < R * δ := mul_lt_mul_of_pos_left hts hRpos
    rwa [hRδ] at hmul
  have hsecond : 2 * ν.real Kᶜ ≤ ε / 2 := by
    nlinarith
  have hsplit :
      charFun ν t - charFun ν s =
        (∫ x, g x ∂(ν.restrict K)) + ∫ x, g x ∂(ν.restrict Kᶜ) := by
    calc
      charFun ν t - charFun ν s = ∫ x, g x ∂ν := by
        simpa [g] using charFun_sub_eq_integral_innerProbChar_sub ν t s
      _ = ∫ x, g x ∂(ν.restrict K + ν.restrict Kᶜ) := by
        rw [Measure.restrict_add_restrict_compl hKmeas]
      _ = (∫ x, g x ∂(ν.restrict K)) + ∫ x, g x ∂(ν.restrict Kᶜ) := by
        rw [integral_add_measure hgK hgKc]
  -- Combine the compact-part bound and the tight tail estimate into one common modulus.
  calc
    dist (F μ t) (F μ s) = ‖charFun ν t - charFun ν s‖ := by
      simp [F, ν, dist_eq_norm]
    _ = ‖(∫ x, g x ∂(ν.restrict K)) + ∫ x, g x ∂(ν.restrict Kᶜ)‖ := by
      rw [hsplit]
    _ ≤ ‖∫ x, g x ∂(ν.restrict K)‖ + ‖∫ x, g x ∂(ν.restrict Kᶜ)‖ := norm_add_le _ _
    _ ≤ R * dist t s + 2 * ν.real Kᶜ := add_le_add hIntK hIntKc
    _ < ε := by
      have hsum : R * dist t s + 2 * ν.real Kᶜ < ε / 4 + ε / 2 := by
        exact add_lt_add_of_lt_of_le hfirst hsecond
      nlinarith

/-- Every characteristic function of a probability measure on `ℝ^d` is uniformly continuous. -/
-- Proof sketch: apply the uniform equicontinuity theorem to the singleton family `{μ}`; singleton
-- families are tight, and then extract uniform continuity of the unique member from
-- `Set.UniformEquicontinuous.uniformContinuous_of_mem`.
theorem ProbabilityMeasure.uniformContinuous_charFun
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    UniformContinuous (charFun (μ : Measure (EuclideanSpace ℝ (Fin d)))) := by
  have hsingleton :
      IsTightMeasureSet
        ((↑) '' ({μ} : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) :
          Set (Measure (EuclideanSpace ℝ (Fin d)))) := by
    simpa only [Set.image_singleton] using
      (isTightMeasureSet_singleton (μ := (μ : Measure (EuclideanSpace ℝ (Fin d)))))
  have heq :=
    uniformEquicontinuous_charFun_of_isTight
      ({μ} : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) hsingleton
  -- The singleton family contributes exactly one characteristic function to the equicontinuous set.
  exact heq.uniformContinuous_of_mem ⟨↑μ, ⟨μ, by simp, rfl⟩, rfl⟩

end MeasureTheory

open MeasureTheory

/-- The canonical embedding `ℝ → ℝ¹` is a.e.-measurable for every
measure. -/
private lemma aemeasurable_realToEuclidean1 (μ : Measure ℝ) : AEMeasurable realToEuclidean1 μ :=
  EuclideanSpace.Scalar.continuous_realToEuclidean1.measurable.aemeasurable

/-- Push a real probability law to `EuclideanSpace ℝ (Fin 1)` along
the canonical embedding. -/
@[expose] noncomputable def pushRealToEuclidean1 (μ : ProbabilityMeasure ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 1)) :=
  μ.map realToEuclidean1

/-- Pushing a real probability law along `realToEuclidean1` preserves its characteristic
function after reading the unique coordinate. -/
lemma charFun_map_realToEuclidean1 (μ : ProbabilityMeasure ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    charFun (pushRealToEuclidean1 μ : Measure (EuclideanSpace ℝ (Fin 1))) x =
      charFun (μ : Measure ℝ) (euclidean1ToReal x) := by
  change
    charFun (Measure.map realToEuclidean1 (μ : Measure ℝ)) x =
      charFun (μ : Measure ℝ) (euclidean1ToReal x)
  rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply_real,
    MeasureTheory.integral_map (aemeasurable_realToEuclidean1 (μ : Measure ℝ)) (by fun_prop)]
  apply integral_congr_ae
  filter_upwards with t
  have hinner : inner ℝ (EuclideanSpace.single (0 : Fin 1) t) x = euclidean1ToReal x * t := by
    simpa [euclidean1ToReal, mul_comm] using
      (EuclideanSpace.inner_single_left (i := (0 : Fin 1)) t x)
  simp only [realToEuclidean1, hinner, Complex.ofReal_mul]
