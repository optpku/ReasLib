module

public import ReasLib.Probability.ConvergenceInDistribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

open Filter
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

universe u v

noncomputable section

variable {Ω : ℕ → Type u} {Ω' : Type v}
variable {m : ∀ n, MeasurableSpace (Ω n)} {m' : MeasurableSpace Ω'}
variable {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
variable {μ' : Measure Ω'} [IsProbabilityMeasure μ']
variable {X : (n : ℕ) → Ω n → ℝ} {Z : Ω' → ℝ}

/-- Weak convergence in distribution implies lower semicontinuity of
the absolute `s`-moment for every positive exponent `s`. -/
lemma TendstoInDistribution.lintegral_abs_rpow_le_liminf {s : ℝ} (hs : 0 < s)
    (hXZ : TendstoInDistribution X atTop Z μ μ') :
    ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ s) ∂μ' ≤
      liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ s) ∂μ n) atTop := by
  exact hXZ.lintegral_le_liminf
    (continuous_abs.rpow_const fun _ ↦ Or.inr hs.le)
    (fun x ↦ Real.rpow_nonneg (abs_nonneg x) s)

-- Proof sketch: apply the portmanteau lower-semicontinuity inequality to the nonnegative lower
-- semicontinuous test function `x ↦ |x|`, written as an `ENNReal`-valued lower integral of the
-- laws of the random variables.
/-- Under convergence in distribution, the first absolute moment
of the limit is bounded above by the liminf of the first absolute moments of the approximating
random variables, interpreted as nonnegative extended expectations. -/
theorem TendstoInDistribution.lintegral_abs_le_liminf
    (hXZ : TendstoInDistribution X atTop Z μ μ') :
    ∫⁻ ω, ENNReal.ofReal |Z ω| ∂μ' ≤
      liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal |X n ω| ∂μ n) atTop := by
  -- Proof comment: specialize the general absolute-power lower-semicontinuity lemma to `s = 1`.
  simpa using
    (TendstoInDistribution.lintegral_abs_rpow_le_liminf (s := 1) zero_lt_one hXZ)

/-- The fixed cutoff value `min (|x| ^ p) (A ^ p)` is nonnegative. -/
private lemma absRpowCutoff_nonneg {A p x : ℝ} (hA : 0 < A) :
    0 ≤ min (|x| ^ p) (A ^ p) := by
  positivity

/-- The NNReal-valued cutoff profile is continuous. -/
private lemma continuous_absRpowCutoff {A p : ℝ} (hA : 0 < A) (hp : 0 < p) :
    Continuous
      (fun x : ℝ ↦
        (⟨min (|x| ^ p) (A ^ p), absRpowCutoff_nonneg (x := x) hA⟩ : NNReal)) := by
  -- Proof comment: continuity comes from the real-valued cutoff and the subtype embedding into
  -- `NNReal`.
  exact
    Continuous.subtype_mk
      ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).min continuous_const)
      (fun x ↦ absRpowCutoff_nonneg (x := x) hA)

/-- The NNReal-valued cutoff stays within the bounded interval
`[0, A ^ p]`, so any two values are at distance at most `A ^ p`. -/
private lemma dist_absRpowCutoff_le {A p : ℝ} (hA : 0 < A) :
    ∀ x y : ℝ,
      dist
          ((⟨min (|x| ^ p) (A ^ p), absRpowCutoff_nonneg (x := x) hA⟩ : NNReal))
          ((⟨min (|y| ^ p) (A ^ p), absRpowCutoff_nonneg (x := y) hA⟩ : NNReal))
        ≤ A ^ p := by
  intro x y
  change |(min (|x| ^ p) (A ^ p) : ℝ) - (min (|y| ^ p) (A ^ p) : ℝ)| ≤ A ^ p
  have hx_le : min (|x| ^ p) (A ^ p) ≤ A ^ p := min_le_right _ _
  have hy_le : min (|y| ^ p) (A ^ p) ≤ A ^ p := min_le_right _ _
  have hx_nonneg : 0 ≤ min (|x| ^ p) (A ^ p) := absRpowCutoff_nonneg (x := x) hA
  have hy_nonneg : 0 ≤ min (|y| ^ p) (A ^ p) := absRpowCutoff_nonneg (x := y) hA
  refine abs_le.mpr ?_
  constructor <;> linarith

/-- The bounded cutoff `x ↦ min (|x| ^ p) (A ^ p)` defines a
nonnegative bounded continuous test function. -/
def absRpowCutoff {A p : ℝ} (hA : 0 < A) (hp : 0 < p) :
    ℝ →ᵇ NNReal :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ ⟨min (|x| ^ p) (A ^ p), absRpowCutoff_nonneg hA⟩,
      continuous_absRpowCutoff hA hp⟩
    (A ^ p) (dist_absRpowCutoff_le hA)

/-- The extended nonnegative value of an absolute-power cutoff is the minimum of the
absolute power and the cutoff power. -/
theorem coe_absRpowCutoff_apply {A p : ℝ} (hA : 0 < A) (hp : 0 < p) (x : ℝ) :
    (absRpowCutoff hA hp x : ℝ≥0∞) = ENNReal.ofReal (min (|x| ^ p) (A ^ p)) :=
  (ENNReal.ofReal_eq_coe_nnreal (absRpowCutoff_nonneg hA)).symm

/-- Weak convergence in distribution gives convergence of the fixed
cutoff absolute `p`-moments. -/
lemma TendstoInDistribution.tendsto_lintegral_abs_rpow_cutoff {A p : ℝ}
    (hA : 0 < A) (hp : 0 < p) (hXZ : TendstoInDistribution X atTop Z μ μ') :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (min (|X n ω| ^ p) (A ^ p)) ∂μ n) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (min (|Z ω| ^ p) (A ^ p)) ∂μ')) := by
  simpa only [coe_absRpowCutoff_apply] using hXZ.tendsto_lintegral (absRpowCutoff hA hp)

/-- Above the cutoff level `A`, the `p`-th power is controlled by
`A ^ (p - r)` times the `r`-th power. -/
private lemma rpow_le_cutoff_mul_rpow {A p r t : ℝ} (hA : 0 < A) (hpr : p < r) (ht : A ≤ t) :
    t ^ p ≤ A ^ (p - r) * t ^ r := by
  have ht_pos : 0 < t := lt_of_lt_of_le hA ht
  have hbase :
      t ^ (p - r) ≤ A ^ (p - r) :=
    Real.rpow_le_rpow_of_nonpos hA ht (sub_nonpos.mpr hpr.le)
  -- Proof comment: compare the negative exponent `p - r` on the larger base `t`, then multiply
  -- back by the nonnegative factor `t ^ r`.
  calc
    t ^ p = t ^ (p - r) * t ^ r := by
      symm
      rw [← Real.rpow_add ht_pos, sub_add_cancel]
    _ ≤ A ^ (p - r) * t ^ r := by
      exact mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg (le_of_lt ht_pos) r)

/-- Pointwise, the full absolute `p`-power is bounded by the fixed
cutoff plus the higher-moment tail term. -/
private lemma abs_rpow_le_cutoff_add_tail {A p r x : ℝ} (hA : 0 < A) (hp : 0 < p)
    (hpr : p < r) :
    ENNReal.ofReal (|x| ^ p) ≤
      ENNReal.ofReal (min (|x| ^ p) (A ^ p)) +
        ENNReal.ofReal (A ^ (p - r)) * ENNReal.ofReal (|x| ^ r) := by
  by_cases hxA : |x| ≤ A
  · have hmin : min (|x| ^ p) (A ^ p) = |x| ^ p := by
      apply min_eq_left
      exact Real.rpow_le_rpow (abs_nonneg x) hxA hp.le
    -- Proof comment: below the cutoff, the truncated term already equals the full `p`-power.
    rw [hmin]
    exact le_add_of_nonneg_right bot_le
  · have hAx : A ≤ |x| := le_of_not_ge hxA
    have htail : |x| ^ p ≤ A ^ (p - r) * |x| ^ r :=
      rpow_le_cutoff_mul_rpow hA hpr hAx
    have hmul :
        ENNReal.ofReal (A ^ (p - r) * |x| ^ r) =
          ENNReal.ofReal (A ^ (p - r)) * ENNReal.ofReal (|x| ^ r) := by
      rw [ENNReal.ofReal_mul (by positivity)]
    -- Proof comment: above the cutoff, the tail estimate absorbs the full `p`-power, while the
    -- truncated term contributes only an extra nonnegative summand.
    calc
      ENNReal.ofReal (|x| ^ p)
          ≤ ENNReal.ofReal (A ^ (p - r) * |x| ^ r) := ENNReal.ofReal_le_ofReal htail
      _ = ENNReal.ofReal (A ^ (p - r)) * ENNReal.ofReal (|x| ^ r) := hmul
      _ ≤ ENNReal.ofReal (min (|x| ^ p) (A ^ p)) +
          ENNReal.ofReal (A ^ (p - r)) * ENNReal.ofReal (|x| ^ r) := by
        exact le_add_of_nonneg_left bot_le

/-- Integrating the pointwise cutoff estimate bounds the full
absolute `p`-moment by the truncated moment plus a higher-moment tail term. -/
lemma lintegral_abs_rpow_le_cutoff_add_tail
    {α : Type*} {_ : MeasurableSpace α} {ν : Measure α} {Y : α → ℝ}
    (hY : AEMeasurable Y ν) {A p r : ℝ} (hA : 0 < A) (hp : 0 < p) (hpr : p < r) :
    ∫⁻ x, ENNReal.ofReal (|Y x| ^ p) ∂ν ≤
      ∫⁻ x, ENNReal.ofReal (min (|Y x| ^ p) (A ^ p)) ∂ν +
        ENNReal.ofReal (A ^ (p - r)) * ∫⁻ x, ENNReal.ofReal (|Y x| ^ r) ∂ν := by
  have hmeas_r :
      AEMeasurable (fun x : α ↦ ENNReal.ofReal (|Y x| ^ r)) ν := by
    have hpow_meas :
        AEMeasurable (fun x : α ↦ |Y x| ^ r) ν := by
      have hbase_meas : Measurable (fun t : ℝ ↦ |t| ^ r) :=
        (continuous_abs.rpow_const fun _ ↦ Or.inr (le_trans hp.le hpr.le)).measurable
      exact hbase_meas.comp_aemeasurable hY
    exact hpow_meas.ennreal_ofReal
  have hmeas_tail :
      AEMeasurable
        (fun x : α ↦ ENNReal.ofReal (A ^ (p - r)) * ENNReal.ofReal (|Y x| ^ r)) ν :=
    hmeas_r.const_mul (ENNReal.ofReal (A ^ (p - r)))
  -- Proof comment: integrate the pointwise bound and then pull the constant tail factor out of
  -- the higher-moment integral.
  calc
    ∫⁻ x, ENNReal.ofReal (|Y x| ^ p) ∂ν
      ≤ ∫⁻ x,
          (ENNReal.ofReal (min (|Y x| ^ p) (A ^ p)) +
            ENNReal.ofReal (A ^ (p - r)) * ENNReal.ofReal (|Y x| ^ r)) ∂ν := by
        exact lintegral_mono fun x ↦ abs_rpow_le_cutoff_add_tail hA hp hpr
    _ = ∫⁻ x, ENNReal.ofReal (min (|Y x| ^ p) (A ^ p)) ∂ν +
          ∫⁻ x, ENNReal.ofReal (A ^ (p - r)) * ENNReal.ofReal (|Y x| ^ r) ∂ν := by
        rw [lintegral_add_right' _ hmeas_tail]
    _ = ∫⁻ x, ENNReal.ofReal (min (|Y x| ^ p) (A ^ p)) ∂ν +
          ENNReal.ofReal (A ^ (p - r)) * ∫⁻ x, ENNReal.ofReal (|Y x| ^ r) ∂ν := by
        rw [lintegral_const_mul'' _ hmeas_r]

/-- The increasing cutoffs
`ENNReal.ofReal (min (|x| ^ p) (((N + 1 : ℝ) ^ p)))` converge pointwise to
`ENNReal.ofReal (|x| ^ p)`. -/
private lemma iSup_abs_rpow_cutoff_eq {p : ℝ} (hp : 0 < p) (x : ℝ) :
    (⨆ N : ℕ, ENNReal.ofReal (min (|x| ^ p) (((N + 1 : ℝ) ^ p)))) =
      ENNReal.ofReal (|x| ^ p) := by
  apply le_antisymm
  · refine iSup_le ?_
    intro N
    exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
  · let N : ℕ := ⌈|x|⌉₊
    have hx_le : |x| ≤ (N + 1 : ℝ) := by
      calc
        |x| ≤ (N : ℝ) := by
          simpa [N] using (Nat.le_ceil (|x|))
        _ ≤ (N + 1 : ℝ) := by
          exact le_add_of_nonneg_right zero_le_one
    have hpow_le : |x| ^ p ≤ ((N + 1 : ℝ) ^ p) := by
      exact Real.rpow_le_rpow (abs_nonneg x) hx_le hp.le
    have hmin : min (|x| ^ p) (((N + 1 : ℝ) ^ p)) = |x| ^ p := min_eq_left hpow_le
    calc
      ENNReal.ofReal (|x| ^ p) = ENNReal.ofReal (min (|x| ^ p) (((N + 1 : ℝ) ^ p)) ) := by
        rw [hmin]
      _ ≤ ⨆ M : ℕ, ENNReal.ofReal (min (|x| ^ p) (((M + 1 : ℝ) ^ p))) := by
        exact le_iSup_of_le N le_rfl

/-- A fixed truncation level `A` controls the limsup of the
absolute `p`-moments by the corresponding truncated limit moment plus a tail term coming from an
arbitrary uniform bound on the absolute `r`-moments. -/
private lemma limsup_abs_rpow_le_cutoff_add_tail {p r A : ℝ} (hA : 0 < A) (hp : 0 < p) (hpr : p < r)
    (hXZ : TendstoInDistribution X atTop Z μ μ') {B : ENNReal}
    (hB : ∀ n, ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ r) ∂μ n ≤ B) :
    limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ n) atTop ≤
      ∫⁻ ω, ENNReal.ofReal (min (|Z ω| ^ p) (A ^ p)) ∂μ' +
        ENNReal.ofReal (A ^ (p - r)) * B := by
  -- Route correction: compare the `p`-moments directly with a convergent cutoff envelope, rather
  -- than splitting `limsup` across a variable tail term.
  let y : ℕ → ENNReal := fun n ↦
    ∫⁻ ω, ENNReal.ofReal (min (|X n ω| ^ p) (A ^ p)) ∂μ n +
      ENNReal.ofReal (A ^ (p - r)) * B
  have hy_le :
      ∀ n, ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ n ≤ y n := by
    intro n
    -- Proof comment: first use the integrated cutoff estimate, then replace the varying `r`-moment
    -- by the uniform bound `B`.
    calc
      ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ n
        ≤ ∫⁻ ω, ENNReal.ofReal (min (|X n ω| ^ p) (A ^ p)) ∂μ n +
            ENNReal.ofReal (A ^ (p - r)) *
              ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ r) ∂μ n := by
            simpa using
              (lintegral_abs_rpow_le_cutoff_add_tail
                (ν := μ n) (Y := X n) (hY := hXZ.forall_aemeasurable n)
                (A := A) (p := p) (r := r) hA hp hpr)
      _ ≤ ∫⁻ ω, ENNReal.ofReal (min (|X n ω| ^ p) (A ^ p)) ∂μ n +
          ENNReal.ofReal (A ^ (p - r)) * B := by
            gcongr
            exact hB n
      _ = y n := rfl
  have hy_tendsto :
      Tendsto y atTop
        (𝓝
          (∫⁻ ω, ENNReal.ofReal (min (|Z ω| ^ p) (A ^ p)) ∂μ' +
            ENNReal.ofReal (A ^ (p - r)) * B)) := by
    have hcutoff :=
      TendstoInDistribution.tendsto_lintegral_abs_rpow_cutoff
        (X := X) (Z := Z) (μ := μ) (μ' := μ') (A := A) (p := p) hA hp hXZ
    have hconst :
        Tendsto (fun _ : ℕ ↦ ENNReal.ofReal (A ^ (p - r)) * B) atTop
          (𝓝 (ENNReal.ofReal (A ^ (p - r)) * B)) :=
      tendsto_const_nhds
    -- Proof comment: the envelope sequence converges because only the cutoff term varies with `n`.
    simpa [y] using hcutoff.add hconst
  -- Proof comment: `limsup` respects eventual pointwise domination, and the envelope limit
  -- identifies the final right-hand side.
  calc
    limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ n) atTop ≤ limsup y atTop := by
      exact Filter.limsup_le_limsup (Filter.Eventually.of_forall hy_le)
    _ =
        ∫⁻ ω, ENNReal.ofReal (min (|Z ω| ^ p) (A ^ p)) ∂μ' +
          ENNReal.ofReal (A ^ (p - r)) * B := by
            exact hy_tendsto.limsup_eq

/-- The truncated absolute `p`-moments along the limit variable
increase to the full absolute `p`-moment. -/
lemma tendsto_lintegral_abs_rpow_cutoff_atTop {p : ℝ} (hp : 0 < p)
    {ν : Measure Ω'} (hZ : AEMeasurable Z ν) :
    Tendsto
      (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (min (|Z ω| ^ p) (((N + 1 : ℝ) ^ p))) ∂ν)
      atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂ν)) := by
  have hcutoff_meas :
      ∀ N : ℕ,
        AEMeasurable
          (fun ω : Ω' ↦ ENNReal.ofReal (min (|Z ω| ^ p) (((N + 1 : ℝ) ^ p)))) ν := by
    intro N
    have hreal_meas :
        AEMeasurable (fun ω : Ω' ↦ min (|Z ω| ^ p) (((N + 1 : ℝ) ^ p))) ν := by
      have hbase_meas : Measurable (fun t : ℝ ↦ min (|t| ^ p) (((N + 1 : ℝ) ^ p)) ) :=
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).min continuous_const).measurable
      exact hbase_meas.comp_aemeasurable hZ
    exact hreal_meas.ennreal_ofReal
  have hcutoff_mono (ω : Ω') :
      Monotone fun N : ℕ ↦ ENNReal.ofReal (min (|Z ω| ^ p) (((N + 1 : ℝ) ^ p))) := by
    intro N M hNM
    apply ENNReal.ofReal_le_ofReal
    apply min_le_min_left
    have hcast : (N : ℝ) ≤ M := Nat.cast_le.mpr hNM
    exact Real.rpow_le_rpow (by positivity) (add_le_add hcast le_rfl) hp.le
  have hintegral_mono :
      Monotone fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (min (|Z ω| ^ p) (((N + 1 : ℝ) ^ p))) ∂ν :=
    fun _ _ hNM ↦ lintegral_mono (fun ω ↦ hcutoff_mono ω hNM)
  -- Monotone convergence commutes the cutoff supremum with the lower integral.
  simpa only [← lintegral_iSup' hcutoff_meas (Eventually.of_forall hcutoff_mono),
    iSup_abs_rpow_cutoff_eq hp] using tendsto_atTop_iSup hintegral_mono

/-- The tail factor `((N + 1)^ (p - r))` vanishes in `ENNReal`
when `p < r`, and multiplication by a finite constant preserves that limit. -/
private lemma tendsto_abs_rpow_tail_zero {p r : ℝ} (hpr : p < r) {B : ENNReal} (hB_lt_top : B < ⊤) :
    Tendsto (fun N : ℕ ↦ ENNReal.ofReal (((N + 1 : ℝ) ^ (p - r))) * B) atTop (𝓝 0) := by
  have hNatSucc : Tendsto (fun N : ℕ ↦ N + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hshiftNat : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNatSucc
  have hshift : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)) atTop atTop := by
    -- Proof comment: shifting the natural parameter by one does not change its divergence to
    -- `atTop`.
    simpa [Nat.cast_add, Nat.cast_one] using hshiftNat
  have hpow :
      Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) ^ (p - r))) atTop (𝓝 (0 : ℝ)) := by
    have hpow' :
        Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) ^ (-(r - p)))) atTop (𝓝 (0 : ℝ)) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hpr)).comp hshift
    have hexp : p - r = -(r - p) := by ring
    -- Proof comment: rewrite the exponent as a negative power and invoke the standard asymptotic
    -- decay lemma.
    convert hpow' using 1
    funext N
    rw [hexp]
  have hofReal :
      Tendsto (fun N : ℕ ↦ ENNReal.ofReal (((N + 1 : ℝ) ^ (p - r)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hpow
  -- Proof comment: multiplying by the finite constant `B` preserves the vanishing limit.
  simpa using ENNReal.Tendsto.mul_const hofReal (Or.inr hB_lt_top.ne)

/-- A uniform bound on the absolute `r`-moments forces the limsup of
the absolute `p`-moments to stay below the limit moment. -/
private lemma limsup_lintegral_abs_rpow_le_of_bounded_moment {p r : ℝ} (hp : 0 < p) (hpr : p < r)
    (hXZ : TendstoInDistribution X atTop Z μ μ')
    (hbound : sSup (Set.range fun n ↦ ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ r) ∂μ n) < ⊤) :
    limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ n) atTop ≤
      ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂μ' := by
  let B : ENNReal :=
    sSup (Set.range fun n ↦ ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ r) ∂μ n)
  have hB_lt_top : B < ⊤ := by
    simpa [B] using hbound
  have hB :
      ∀ n, ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ r) ∂μ n ≤ B := by
    intro n
    exact le_csSup ⟨⊤, fun _ _ ↦ le_top⟩ (Set.mem_range_self n)
  let u : ℕ → ENNReal := fun N ↦
    ∫⁻ ω, ENNReal.ofReal (min (|Z ω| ^ p) (((N + 1 : ℝ) ^ p))) ∂μ' +
      ENNReal.ofReal (((N + 1 : ℝ) ^ (p - r))) * B
  have hlimsup_le_u :
      ∀ N, limsup (fun n ↦ ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ n) atTop ≤ u N := by
    intro N
    have hN_pos : 0 < (N + 1 : ℝ) := by positivity
    -- Proof comment: each fixed cutoff level gives a limsup bound by the corresponding cutoff
    -- limit moment plus the tail term controlled by the common `r`-moment bound `B`.
    simpa [u] using
      (limsup_abs_rpow_le_cutoff_add_tail
        (X := X) (Z := Z) (μ := μ) (μ' := μ') (A := (N + 1 : ℝ)) (p := p) (r := r)
        hN_pos hp hpr hXZ hB)
  have hcutoff_tendsto :
      Tendsto
        (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal (min (|Z ω| ^ p) (((N + 1 : ℝ) ^ p))) ∂μ')
        atTop
        (𝓝 (∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂μ')) := by
    exact
      tendsto_lintegral_abs_rpow_cutoff_atTop
        (Z := Z) (ν := μ') hp hXZ.aemeasurable_limit
  have htail_tendsto :
      Tendsto (fun N : ℕ ↦ ENNReal.ofReal (((N + 1 : ℝ) ^ (p - r))) * B) atTop (𝓝 0) := by
    exact tendsto_abs_rpow_tail_zero (p := p) (r := r) hpr hB_lt_top
  have hu_tendsto :
      Tendsto u atTop (𝓝 (∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂μ')) := by
    -- Proof comment: the envelope converges because the cutoff term increases to the full moment
    -- and the tail factor vanishes.
    simpa [u] using hcutoff_tendsto.add htail_tendsto
  -- Proof comment: compare the constant limsup with the convergent envelope and pass to limits.
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hu_tendsto hlimsup_le_u

-- Proof sketch: first apply the continuous mapping theorem to `x ↦ |x| ^ p` to obtain
-- convergence in distribution of the `p`-th absolute powers, then use the uniform `r`-moment
-- bound with `r > p` to get uniform integrability and conclude convergence of the corresponding
-- moments by Vitali/portmanteau.
/-- If `0 < p < r` and the `r`-th absolute moments are
uniformly bounded, then the `p`-th absolute moments converge along the distributional limit,
again in the extended nonnegative sense. -/
theorem TendstoInDistribution.tendsto_lintegral_abs_rpow_of_bounded_moment
    {p r : ℝ} (hp : 0 < p) (hpr : p < r)
    (hXZ : TendstoInDistribution X atTop Z μ μ')
    (hbound : sSup (Set.range fun n ↦ ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ r) ∂μ n) < ⊤) :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (|X n ω| ^ p) ∂μ n) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (|Z ω| ^ p) ∂μ')) := by
  -- Proof comment: combine the already-proved liminf inequality with the fixed-cutoff limsup
  -- bound; the order-topology criterion then upgrades these two one-sided estimates to convergence.
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · exact TendstoInDistribution.lintegral_abs_rpow_le_liminf hp hXZ
  · exact limsup_lintegral_abs_rpow_le_of_bounded_moment hp hpr hXZ hbound


end

end MeasureTheory
