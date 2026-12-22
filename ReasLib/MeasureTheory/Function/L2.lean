/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang, Xuanzhi Ren
Integration reference: https://github.com/optpku/ReasBook
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import ReasLib.MeasureTheory.Function.LpSeminorm.Power
public import ReasLib.MeasureTheory.Function.LpSeminorm
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.Linarith

/-!
# Inner products and norms of square-integrable functions

The real `L²` inner product is the integral of the pointwise product.
The squared `L²` norm is the integral of the pointwise square for real
functions and of the squared pointwise norm for general normed groups.
These identities give formulas for the distance between classes in terms
of their representatives and for the seminorm of a representative.

The integral of the pointwise product also defines a positive semidefinite
bracket on the submodule of square-integrable real functions. For
Hilbert-valued functions on `[0, T]`, the module gives the corresponding
inner product formula using restricted Lebesgue measure.
-/

@[expose] public section

namespace MeasureTheory.L2

open scoped MeasureTheory InnerProductSpace

/-- The squared L² norm is the integral of the pointwise squared norm,
even when the target group has no inner product. -/
theorem norm_sq_eq_integral_norm_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (g : Lp E 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [(Lp.memLp g).integral_norm_sq_eq_eLpNorm_toReal_sq, Lp.norm_def]

/-- Squared distance computed on any pair of representatives. -/
theorem norm_sub_sq_eq_integral_norm_sub_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f g : Lp E 2 μ} {F G : α → E}
    (hf : f =ᵐ[μ] F) (hg : g =ᵐ[μ] G) :
    ‖f - g‖ ^ 2 = ∫ x, ‖F x - G x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_integral_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg, Lp.coeFn_sub f g] with x hfx hgx hx
  rw [hx, Pi.sub_apply, hfx, hgx]

/-- The canonical inner product of two real-valued L² functions is the integral of
their pointwise product. -/
theorem inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : α →₂[μ] ℝ) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [RCLike.inner_apply', RCLike.conj_to_real]

/-- Over any measure `μ`, the norm of a real-valued L² function is the square root
of the integral of its pointwise square. -/
theorem norm_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α →₂[μ] ℝ) : ‖f‖ = Real.sqrt (∫ x, (f x) ^ (2 : ℕ) ∂μ) := by
  rw [norm_eq_sqrt_real_inner f, inner_eq_integral_mul f f]
  simp only [pow_two]

/-- The squared norm of a real-valued L² function is the integral of its pointwise square. -/
theorem norm_sq_eq_integral_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using norm_sq_eq_integral_norm_sq f

/-- The squared norm of the canonical `L²` class of a real function equals its second moment. -/
lemma toLp_norm_sq_eq_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ ω, f ω ^ 2 ∂μ := by
  rw [norm_sq_eq_integral_sq]
  exact integral_congr_ae (hf.coeFn_toLp.pow_const 2)

/-- The squared L² norm of the difference of two real-valued L² functions is the integral
of the squared difference of any almost-everywhere representatives `F` and `G`. -/
theorem norm_sub_sq_eq_integral_sq {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω}
    {f g : Lp ℝ 2 μ} {F G : Ω → ℝ} (hf : f =ᵐ[μ] F) (hg : g =ᵐ[μ] G) :
    ‖f - g‖ ^ 2 = ∫ ω, (F ω - G ω) ^ 2 ∂μ := by
  simpa only [Real.norm_eq_abs, sq_abs] using norm_sub_sq_eq_integral_norm_sub_sq hf hg

/-- For a positive endpoint `T` and a real inner product space `H`, the canonical inner
product on `L²([0, T]; H)` is the Lebesgue integral over `[0, T]` of the pointwise
inner product. -/
theorem inner_eq_integral_Icc_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ} (_hT : 0 < T) (x y : ℝ →₂[volume.restrict (Set.Icc 0 T)] H) :
    ⟪x, y⟫_ℝ = ∫ t in Set.Icc 0 T, ⟪x t, y t⟫_ℝ ∂volume := by
  exact inner_def (𝕜 := ℝ) x y

end MeasureTheory.L2

namespace MeasureTheory

open scoped MeasureTheory InnerProductSpace

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The canonical bracket on square-integrable real functions is the integral of their
pointwise product. -/
instance instInnerMemLpSubmoduleTwo : Inner ℝ (mem_lp_submodule 2 μ) where
  inner f g := ∫ x, (f : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ

/-- The integral-of-product bracket on square-integrable real functions is symmetric,
positive semidefinite and linear in the first variable. -/
instance memLpTwoPreInnerProductSpaceCore :
    PreInnerProductSpace.Core ℝ (mem_lp_submodule 2 μ) where
  toInner := instInnerMemLpSubmoduleTwo (μ := μ)
  conj_inner_symm f g := by
    change (∫ x, (g : Ω → ℝ) x * (f : Ω → ℝ) x ∂μ) =
      ∫ x, (f : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ
    simp only [mul_comm]
  re_inner_nonneg f := by
    change 0 ≤ ∫ x, (f : Ω → ℝ) x * (f : Ω → ℝ) x ∂μ
    exact integral_nonneg fun x ↦ mul_self_nonneg ((f : Ω → ℝ) x)
  add_left f g h := by
    change (∫ x, ((f + g : mem_lp_submodule 2 μ) : Ω → ℝ) x * (h : Ω → ℝ) x ∂μ) =
      (∫ x, (f : Ω → ℝ) x * (h : Ω → ℝ) x ∂μ) +
      (∫ x, (g : Ω → ℝ) x * (h : Ω → ℝ) x ∂μ)
    simp_rw [Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add
      ((memLp_of_mem_lp_submodule f).integrable_mul (memLp_of_mem_lp_submodule h))
      ((memLp_of_mem_lp_submodule g).integrable_mul (memLp_of_mem_lp_submodule h))
  smul_left f g r := by
    change (∫ x, ((r • f : mem_lp_submodule 2 μ) : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ) =
      r * (∫ x, (f : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ)
    simp_rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul r (fun x ↦ (f : Ω → ℝ) x * (g : Ω → ℝ) x)

/-- For square-integrable real representatives, the canonical bracket is the integral
of the pointwise product. -/
theorem inner_memLp_two_eq_integral_mul (f g : mem_lp_submodule 2 μ) :
    ⟪f, g⟫_ℝ = ∫ x, (f : Ω → ℝ) x * (g : Ω → ℝ) x ∂μ :=
  rfl

/-- For square-integrable real representatives, the inner product of their `L²(μ)` classes is
the integral of their pointwise product. -/
theorem inner_toLp_eq_integral_mul {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- For a square-integrable real representative, its `L²` seminorm is the square root of the
self-inner product of its canonical class in `L²(μ)`. -/
theorem lpNorm_two_eq_sqrt_inner_toLp {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = Real.sqrt ⟪hf.toLp f, hf.toLp f⟫_ℝ := by
  rw [← toReal_eLpNorm, ← Lp.norm_toLp f hf, norm_eq_sqrt_real_inner]

/-- For a square-integrable real representative, the `L²` seminorm is the square root of the
integral of its pointwise square. -/
theorem lpNorm_two_eq_sqrt_integral_sq {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  simp only [lpNorm_two_eq_sqrt_inner_toLp hf, inner_toLp_eq_integral_mul hf hf, pow_two]

/-- For a square-integrable real function over any measure, the square root of an upper bound
on the integral of its square bounds its extended `L²` seminorm. -/
lemma eLpNorm_two_le_of_integral_sq_le (μ : Measure Ω) {f : Ω → ℝ} (hf_memLp : MemLp f 2 μ)
    {M : ℝ} (hM : ∫ ω, (f ω) ^ 2 ∂μ ≤ M) :
    eLpNorm f 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
  rw [← ofReal_lpNorm hf_memLp, lpNorm_two_eq_sqrt_integral_sq hf_memLp]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hM)

/-- For a square-integrable real representative in `ℒ²(μ)`, the `L²` seminorm is the square root
of its canonical semi-inner product with itself. -/
theorem lpNorm_two_eq_sqrt_inner_memLpSubmodule (f : mem_lp_submodule 2 μ) :
    lpNorm (f : Ω → ℝ) 2 μ = Real.sqrt ⟪f, f⟫_ℝ := by
  simp only [lpNorm_two_eq_sqrt_integral_sq (memLp_of_mem_lp_submodule f),
    inner_memLp_two_eq_integral_mul, pow_two]

end

/-- A square-integrable function into a real inner product space cannot have the
same strictly positive integrated squared coordinate along every vector of an
infinite orthonormal sequence. Finite Bessel bounds constrain the partial sums
of these coordinates by the integral of the squared norm. -/
theorem MemLp.false_of_constant_pos_orthonormal_secondMoment
    {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {μ : Measure Ω} {f : Ω → F} (hf : MemLp f 2 μ)
    {v : ℕ → F} (hv : Orthonormal ℝ v) {c : ℝ} (hc : 0 < c)
    (hmoment : ∀ i, ∫ ω, (inner ℝ (v i) (f ω)) ^ 2 ∂μ = c) : False := by
  let coeff : ℕ → Ω → ℝ := fun i ω ↦ inner ℝ (v i) (f ω)
  have hCoeffInt (i : ℕ) :
      MeasureTheory.Integrable (fun ω ↦ ‖coeff i ω‖ ^ 2) μ := by
    have hCoeffLp : MeasureTheory.MemLp (coeff i) 2 μ := by
      simpa [coeff] using
        (MeasureTheory.MemLp.const_inner (v i) hf)
    simpa using MeasureTheory.MemLp.integrable_norm_pow (p := 2) hCoeffLp (by decide)
  have hfSqInt :
      MeasureTheory.Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := by
    simpa using MeasureTheory.MemLp.integrable_norm_pow (p := 2) hf (by decide)
  have hCoeffIntegral (i : ℕ) :
      ∫ ω, ‖coeff i ω‖ ^ 2 ∂μ = c := by
    calc
      ∫ ω, ‖coeff i ω‖ ^ 2 ∂μ = ∫ ω, (coeff i ω) ^ 2 ∂μ := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, sq_abs]
      _ = c := hmoment i
  have hpartial (N : ℕ) :
      (N : ℝ) * c ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
    have hsumInt :
        ∫ ω, Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2) ∂μ = (N : ℝ) * c := by
      calc
        ∫ ω, Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2) ∂μ
            =
          Finset.sum (Finset.range N) (fun i ↦ ∫ ω, ‖coeff i ω‖ ^ 2 ∂μ) := by
                simpa using
                  (MeasureTheory.integral_finsetSum
                    (s := Finset.range N)
                    (f := fun i ω ↦ ‖coeff i ω‖ ^ 2)
                    (fun i hi ↦ hCoeffInt i))
        _ = Finset.sum (Finset.range N) (fun _ ↦ c) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact hCoeffIntegral i
        _ = (N : ℝ) * c := by
              simp
    have hsumIntegrable :
        MeasureTheory.Integrable
          (fun ω ↦ Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2)) μ := by
      exact MeasureTheory.integrable_finsetSum (Finset.range N) fun i hi ↦ hCoeffInt i
    have hmono :
        (fun ω ↦ Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2)) ≤ᵐ[μ]
          fun ω ↦ ‖f ω‖ ^ 2 := by
      exact Filter.Eventually.of_forall fun ω ↦ by
        simpa [coeff] using (hv.sum_inner_products_le (s := Finset.range N) (x := f ω))
    calc
      (N : ℝ) * c =
          ∫ ω, Finset.sum (Finset.range N) (fun i ↦ ‖coeff i ω‖ ^ 2) ∂μ := by
            symm
            exact hsumInt
      _ ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
            MeasureTheory.integral_mono_ae hsumIntegrable hfSqInt hmono
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ ω, ‖f ω‖ ^ 2 ∂μ) / c)
  have hstrict : ∫ ω, ‖f ω‖ ^ 2 ∂μ < (N : ℝ) * c := by
    have hmul := (div_lt_iff₀ hc).mp hN
    simpa [mul_comm] using hmul
  have hle := hpartial N
  linarith

/-- Subtracting the mean removes exactly the energy of the constant part.
The formulation with an integral equality includes the zero measure. -/
theorem MemLp.integral_norm_sub_sq_of_integral_eq_smul {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → H} (hf : MemLp f 2 ν) {x : H}
    (hx : ∫ y, f y ∂ν = ν.real Set.univ • x) :
    ∫ y, ‖f y - x‖ ^ 2 ∂ν = (∫ y, ‖f y‖ ^ 2 ∂ν) - ν.real Set.univ * ‖x‖ ^ 2 := by
  have hi := hf.integrable (by norm_num)
  have hi₂ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hix := (hi.const_inner (𝕜 := ℝ) x).const_mul 2
  have hd : Integrable (fun y => ‖f y‖ ^ 2 - 2 * ⟪x, f y⟫_ℝ) ν := hi₂.sub hix
  simp_rw [norm_sub_sq_real, real_inner_comm x _]
  rw [integral_add hd (integrable_const _), integral_sub hi₂ hix,
    integral_const_mul, integral_inner hi, hx, real_inner_smul_right,
    real_inner_self_eq_norm_sq, integral_const, smul_eq_mul]
  ring

/-- Orthogonal decomposition into deviation from the average and a constant,
valid also when the measure is zero. -/
theorem MemLp.integral_norm_sub_average_sq_eq
    {X F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : X → F} (hf : MemLp f 2 μ) (c : F) :
    (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) =
      (∫ x, ‖f x - c‖ ^ 2 ∂μ) - μ.real Set.univ * ‖(⨍ y, f y ∂μ) - c‖ ^ 2 := by
  have he : (∫ x, f x - c ∂μ) = μ.real Set.univ • ((⨍ y, f y ∂μ) - c) := by
    rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _), smul_sub,
      ← integral_const, ← integral_const, integral_average]
  have h : MemLp (fun x => f x - c) 2 μ := hf.sub (memLp_const c)
  simpa only [sub_sub_sub_cancel_right] using h.integral_norm_sub_sq_of_integral_eq_smul he

theorem MemLp.integral_sub_average_sq_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, (f x - ⨍ y, f y ∂μ) ^ 2 ∂μ) =
      (∫ x, f x ^ 2 ∂μ) - μ.real Set.univ * (⨍ y, f y ∂μ) ^ 2 := by
  simpa only [sub_zero, Real.norm_eq_abs, sq_abs] using hf.integral_norm_sub_average_sq_eq 0

/-- Total pairwise squared distance is twice the mass times the centered energy.
The identity also holds when the measure vanishes. -/
theorem MemLp.integral_integral_norm_sub_sq
    {X H : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : X → H} (hf : MemLp f 2 μ) :
    (∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ ∂μ) =
      2 * μ.real Set.univ * ∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ := by
  let a := ⨍ y, f y ∂μ
  have ha : MemLp (fun x => f x - a) 2 μ := hf.sub (memLp_const a)
  have hi := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  have he (x : X) : ∫ y, ‖f x - f y‖ ^ 2 ∂μ =
      (∫ y, ‖f y - a‖ ^ 2 ∂μ) + μ.real Set.univ * ‖f x - a‖ ^ 2 := by
    simpa only [a, norm_sub_rev (f x)] using
      (eq_sub_iff_add_eq.mp (hf.integral_norm_sub_average_sq_eq (f x))).symm
  simp_rw [he]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul,
    smul_eq_mul, two_mul, add_mul]

theorem MemLp.integral_norm_sub_average_sq_le
    {X F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : X → F} (hf : MemLp f 2 μ) (c : F) :
    (∫ x, ‖f x - ⨍ y, f y ∂μ‖ ^ 2 ∂μ) ≤ ∫ x, ‖f x - c‖ ^ 2 ∂μ := by
  rw [hf.integral_norm_sub_average_sq_eq c]
  exact sub_le_self _ (by positivity)

theorem MemLp.integral_norm_sub_sq_le_two_difference_add
    {X F : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup F] {f g : X → F}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (c : F) :
    (∫ x, ‖f x - c‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖f x - g x‖ ^ 2 ∂μ) + 2 * ∫ x, ‖g x - c‖ ^ 2 ∂μ := by
  have hdiff : Integrable (fun x => ‖f x - g x‖ ^ 2) μ := (hf.sub hg).norm.integrable_sq
  have hgc : Integrable (fun x => ‖g x - c‖ ^ 2) μ := (hg.sub (memLp_const c)).norm.integrable_sq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hdiff.const_mul 2) (hgc.const_mul 2)]
  apply integral_mono_ae (hf.sub (memLp_const c)).norm.integrable_sq
    ((hdiff.const_mul 2).add (hgc.const_mul 2))
  filter_upwards with x
  have hn : ‖f x - c‖ ≤ ‖f x - g x‖ + ‖g x - c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (f x - g x) (g x - c)
  change ‖f x - c‖ ^ 2 ≤ 2 * ‖f x - g x‖ ^ 2 + 2 * ‖g x - c‖ ^ 2
  nlinarith [sq_nonneg (‖f x - g x‖ - ‖g x - c‖), norm_nonneg (f x - c),
    norm_nonneg (f x - g x), norm_nonneg (g x - c)]

/-- Transfer a square-integral estimate to a nearby function. The small
measure can be any measure dominated by the one controlling the error. -/
theorem MemLp.integral_norm_sub_sq_le_of_comparison
    {X F : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NormedAddCommGroup F]
    {f g : X → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hν : ν ≤ μ)
    {a p : F} {t K : ℝ} (ht : 0 ≤ t) (hK : 4 * t ≤ K)
    (h : (∫ x, ‖g x - a‖ ^ 2 ∂ν) ≤ t * ∫ x, ‖g x - p‖ ^ 2 ∂μ) :
    (∫ x, ‖f x - a‖ ^ 2 ∂ν) ≤
      K * (∫ x, ‖f x - p‖ ^ 2 ∂μ) + (2 + K) * ∫ x, ‖f x - g x‖ ^ 2 ∂μ := by
  have hd : (∫ x, ‖f x - g x‖ ^ 2 ∂ν) ≤ ∫ x, ‖f x - g x‖ ^ 2 ∂μ :=
    integral_mono_measure hν (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hf.sub hg).norm.integrable_sq
  have hr := hg.integral_norm_sub_sq_le_two_difference_add hf p
  simp_rw [norm_sub_rev (g _) (f _)] at hr
  refine ((hf.mono_measure hν).integral_norm_sub_sq_le_two_difference_add
    (hg.mono_measure hν) a).trans ?_
  have hc := h.trans (mul_le_mul_of_nonneg_left hr ht)
  have he := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ ∫ x, ‖f x - p‖ ^ 2 ∂μ from integral_nonneg fun _ => sq_nonneg _)
  have hf := mul_le_mul_of_nonneg_right hK
    (show 0 ≤ ∫ x, ‖f x - g x‖ ^ 2 ∂μ from integral_nonneg fun _ => sq_nonneg _)
  linarith only [hd, hc, he, hf]

end MeasureTheory

end
