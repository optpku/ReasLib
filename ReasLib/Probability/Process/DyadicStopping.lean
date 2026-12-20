/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Filtration
public import ReasLib.Topology.NNReal
public import Mathlib.Probability.Process.Stopping
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Dyadic approximation of stopping times

Rounding a finite stopping time up to the dyadic mesh gives a countably valued
stopping time within one mesh width of the original. The approximations decrease
pointwise to the original time. Their stopping-time σ-algebras form a decreasing
family whose intersection is the original stopping-time σ-algebra when the
filtration is right-continuous.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace ProbabilityTheory

universe u

variable {Ω : Type u}

/-- The dyadic ceiling approximation `t ↦ 2^{-n} ⌈2^n t⌉` applied pointwise to a nonnegative random
time. -/
@[expose] def dyadicCeilApprox (n : ℕ) (τ : Ω → NNReal) : Ω → NNReal :=
  fun ω ↦
    ((Nat.ceil ((((2 : NNReal) ^ n) * τ ω : NNReal) : ℝ) : NNReal) /
      ((2 : NNReal) ^ n))

/-- The dyadic ceiling of a random time at a sample point equals the scalar right-dyadic
approximation of its value there. -/
lemma dyadicCeilApprox_apply_eq_dyadicRightApprox (n : ℕ) (τ : Ω → NNReal) (ω : Ω) :
    dyadicCeilApprox n τ ω = NNReal.dyadicRightApprox (τ ω) n := by
  simp only [dyadicCeilApprox, NNReal.dyadicRightApprox, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_ofNat, mul_comm ((2 : ℝ) ^ n) (τ ω : ℝ)]

/-- The event `{dyadicCeilApprox n τ ≤ t}` is the deterministic
threshold event for `τ` obtained by taking the dyadic predecessor of `t` on the mesh `2^{-n}`. -/
lemma dyadicCeilApprox_event_le_eq (n : ℕ) (τ : Ω → NNReal) (t : NNReal) :
    {ω | (dyadicCeilApprox n τ ω : ENNReal) ≤ t} =
      {ω | (τ ω : ENNReal) ≤
        ((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : NNReal) /
          ((2 : NNReal) ^ n))} := by
  ext ω
  have hbody :
      dyadicCeilApprox n τ ω ≤ t ↔
        τ ω ≤
          ((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : NNReal) /
            ((2 : NNReal) ^ n)) := by
    let c : NNReal := (2 : NNReal) ^ n
    have hc_pos : 0 < c := by
      -- Proof comment: the dyadic scale is strictly positive.
      dsimp [c]
      positivity
    have hDiv :
        dyadicCeilApprox n τ ω ≤ t ↔
          (Nat.ceil (((c * τ ω : NNReal) : ℝ)) : NNReal) ≤ c * t := by
      -- Proof comment: multiply by the positive mesh denominator to remove the quotient.
      dsimp [dyadicCeilApprox, c]
      rw [div_le_iff₀ hc_pos]
      simp [c, mul_comm]
    have hCeilFloor :
        (Nat.ceil (((c * τ ω : NNReal) : ℝ)) : NNReal) ≤ c * t ↔
          Nat.ceil (((c * τ ω : NNReal) : ℝ)) ≤ Nat.floor (((c * t : NNReal) : ℝ)) := by
      constructor
      · intro h
        have hreal :
            ((Nat.ceil (((c * τ ω : NNReal) : ℝ)) : ℕ) : ℝ) ≤ (((c * t : NNReal) : ℝ)) := by
          exact_mod_cast h
        exact Nat.le_floor hreal
      · intro h
        have hnn :
            (Nat.ceil (((c * τ ω : NNReal) : ℝ)) : NNReal) ≤
              (Nat.floor (((c * t : NNReal) : ℝ)) : NNReal) := by
          exact_mod_cast h
        exact le_trans hnn <| by
          have hfloorReal :
              (((Nat.floor (((c * t : NNReal) : ℝ)) : ℕ) : ℝ)) ≤ (((c * t : NNReal) : ℝ)) := by
            exact Nat.floor_le (show 0 ≤ (((c * t : NNReal) : ℝ)) by positivity)
          exact_mod_cast hfloorReal
    have hFloorDiv :
        Nat.ceil (((c * τ ω : NNReal) : ℝ)) ≤ Nat.floor (((c * t : NNReal) : ℝ)) ↔
          τ ω ≤ (Nat.floor (((c * t : NNReal) : ℝ)) : NNReal) / c := by
      constructor
      · intro h
        have hreal : (((c * τ ω : NNReal) : ℝ)) ≤ Nat.floor (((c * t : NNReal) : ℝ)) := by
          exact Nat.ceil_le.mp h
        have hnn' : c * τ ω ≤ (Nat.floor (((c * t : NNReal) : ℝ)) : NNReal) := by
          exact_mod_cast hreal
        exact (le_div_iff₀ hc_pos).2 (by simpa [mul_comm] using hnn')
      · intro h
        have hnn' : c * τ ω ≤ (Nat.floor (((c * t : NNReal) : ℝ)) : NNReal) := by
          have hmul := (le_div_iff₀ hc_pos).1 h
          simpa [mul_comm] using hmul
        have hreal : (((c * τ ω : NNReal) : ℝ)) ≤ Nat.floor (((c * t : NNReal) : ℝ)) := by
          exact_mod_cast hnn'
        exact Nat.ceil_le.2 hreal
    -- Proof comment: the dyadic ceiling only records whether `τ` is below the last mesh point
    -- not exceeding `t`.
    exact hDiv.trans (hCeilFloor.trans hFloorDiv)
  exact_mod_cast hbody

section

variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration NNReal mΩ}

-- Proof sketch: for each deterministic time `t`, the event
-- `{dyadicCeilApprox n τ ≤ t}` can be rewritten as `{τ ≤ k / 2^n}` for the appropriate dyadic
-- predecessor of `t`; this is measurable because `τ` is a stopping time.
/-- The dyadic ceiling approximation of a finite nonnegative stopping time is again a stopping
time. -/
theorem dyadicCeilApprox_isStoppingTime {τ : Ω → NNReal}
    (hτ : IsStoppingTime ℱ fun ω ↦ (τ ω : ENNReal)) (n : ℕ) :
    IsStoppingTime ℱ fun ω ↦ (dyadicCeilApprox n τ ω : ENNReal) := by
  intro t
  let q : NNReal :=
    ((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : NNReal) / ((2 : NNReal) ^ n))
  have hpow_pos : 0 < (2 : NNReal) ^ n := by
    -- Proof comment: the dyadic mesh denominator is positive.
    positivity
  have hq_le_t : q ≤ t := by
    -- Proof comment: the dyadic predecessor of `t` never exceeds `t`.
    dsimp [q]
    refine (div_le_iff₀ hpow_pos).2 ?_
    have hfloor :
        ((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : NNReal)) ≤
          ((2 : NNReal) ^ n) * t := by
      have hfloorReal :
          (((Nat.floor ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) : ℕ) : ℝ)) ≤
            ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) := by
        exact Nat.floor_le (show 0 ≤ ((((2 : NNReal) ^ n) * t : NNReal) : ℝ) by positivity)
      exact_mod_cast hfloorReal
    simpa [mul_comm] using hfloor
  -- Proof comment: rewrite the dyadic event to an original stopping event at time `q`, then move
  -- it forward along the filtration monotonicity `q ≤ t`.
  change MeasurableSet[ℱ t] {ω | (dyadicCeilApprox n τ ω : ENNReal) ≤ t}
  rw [dyadicCeilApprox_event_le_eq n τ t]
  have hq_meas : MeasurableSet[ℱ t] {ω | (τ ω : ENNReal) ≤ (q : ENNReal)} :=
    ℱ.mono hq_le_t _ (hτ.measurableSet_le q)
  simpa only [q, ENNReal.coe_div hpow_pos.ne', ENNReal.coe_pow] using hq_meas

end

/-- A dyadic ceiling overshoots the underlying time by at most one
mesh size. -/
lemma dyadicCeilApprox_le_self_add_mesh
    (m : ℕ) (τ : Ω → NNReal) :
    ∀ ω, dyadicCeilApprox m τ ω ≤ τ ω + ((2 : NNReal) ^ m)⁻¹ := by
  intro ω
  let c : NNReal := (2 : NNReal) ^ m
  have hc_pos : 0 < c := by
    -- Proof comment: the dyadic scale is strictly positive.
    dsimp [c]
    positivity
  have hceil : (Nat.ceil (((c * τ ω : NNReal) : ℝ)) : NNReal) ≤ c * τ ω + 1 := by
    -- Proof comment: the ceiling of a nonnegative real lies at most one unit above the input.
    have hreal := (Nat.ceil_lt_add_one (a := ((c * τ ω : NNReal) : ℝ))
      (by positivity)).le
    exact_mod_cast hreal
  -- Proof comment: divide by the positive dyadic scale and rewrite the one-unit overshoot as one
  -- dyadic mesh width.
  dsimp [dyadicCeilApprox, c]
  rw [div_le_iff₀ hc_pos]
  have haux_eq : c * τ ω + 1 = (τ ω + c⁻¹) * c := by
    calc
      c * τ ω + 1 = c * τ ω + c⁻¹ * c := by
        rw [inv_mul_cancel₀]
        positivity
      _ = τ ω * c + c⁻¹ * c := by
        rw [mul_comm c (τ ω)]
      _ = (τ ω + c⁻¹) * c := by
        rw [add_mul]
  simpa [c] using hceil.trans haux_eq.le

/-- A dyadic ceiling overshoots a deterministic upper bound by at
most one mesh size. -/
lemma dyadicCeilApprox_le_add_mesh
    (m : ℕ) {τ : Ω → NNReal} {T : NNReal} (hτ_le : ∀ ω, τ ω ≤ T) :
    ∀ ω, dyadicCeilApprox m τ ω ≤ T + ((2 : NNReal) ^ m)⁻¹ := by
  intro ω
  exact (dyadicCeilApprox_le_self_add_mesh m τ ω).trans (add_le_add_left (hτ_le ω) _)

/-- The dyadic mesh `2^{-n}` is dominated by the reciprocal mesh
`(n + 1)⁻¹`. -/
private lemma dyadicMesh_le_inv_succ (n : ℕ) :
    ((2 : NNReal) ^ n)⁻¹ ≤ ((n + 1 : ℕ) : NNReal)⁻¹ := by
  have hnat : n + 1 ≤ 2 ^ n := by
    simpa using (Nat.choose_succ_le_two_pow n 1)
  have hnat' : ((n + 1 : ℕ) : NNReal) ≤ (2 : NNReal) ^ n := by
    exact_mod_cast hnat
  simpa [one_div] using
    (one_div_le_one_div_of_le (show (0 : NNReal) < ((n + 1 : ℕ) : NNReal) by positivity) hnat')

/-- Dyadic ceiling approximations converge pointwise to the underlying
finite random time. -/
lemma dyadicCeilApprox_tendsto
    (ρ : Ω → NNReal) :
    ∀ ω, Tendsto (fun m ↦ dyadicCeilApprox m ρ ω) atTop (𝓝 (ρ ω)) := by
  intro ω
  simpa only [dyadicCeilApprox_apply_eq_dyadicRightApprox] using
    NNReal.tendsto_dyadicRightApprox (ρ ω)

/-- Dyadic ceilings always stay to the right of the original time. -/
lemma self_le_dyadicCeilApprox
    (n : ℕ) (τ : Ω → NNReal) :
    ∀ ω, τ ω ≤ dyadicCeilApprox n τ ω := by
  intro ω
  rw [dyadicCeilApprox_apply_eq_dyadicRightApprox]
  exact NNReal.le_dyadicRightApprox (τ ω) n

/-- The dyadic ceiling approximation is monotone in the underlying
time. -/
lemma dyadicCeilApprox_mono
    (n : ℕ) {τ η : Ω → NNReal} (hτη : τ ≤ η) :
    dyadicCeilApprox n τ ≤ dyadicCeilApprox n η := by
  intro ω
  let c : NNReal := (2 : NNReal) ^ n
  have hc_pos : 0 < c := by
    -- Proof comment: the common dyadic scale is strictly positive, so the order comparison
    -- reduces to monotonicity of multiplication and of the ceiling map.
    dsimp [c]
    positivity
  have hmul :
      (((c * τ ω : NNReal) : ℝ)) ≤ (((c * η ω : NNReal) : ℝ)) := by
    exact_mod_cast (mul_le_mul_right (hτη ω) c)
  have hceil :
      (Nat.ceil (((c * τ ω : NNReal) : ℝ)) : NNReal) ≤
        (Nat.ceil (((c * η ω : NNReal) : ℝ)) : NNReal) := by
    exact_mod_cast (Nat.ceil_le_ceil hmul)
  -- Proof comment: dividing the two ordered ceilings by the same positive dyadic scale preserves
  -- the inequality.
  change
    (Nat.ceil (((c * τ ω : NNReal) : ℝ)) : NNReal) / c ≤
      (Nat.ceil (((c * η ω : NNReal) : ℝ)) : NNReal) / c
  refine NNReal.div_le_of_le_mul ?_
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one]
  exact hceil

/-- Refining the dyadic mesh can only decrease the ceiling
approximation. -/
private lemma dyadicCeilApprox_succ_le
    (n : ℕ) (τ : Ω → NNReal) :
    ∀ ω, dyadicCeilApprox (n + 1) τ ω ≤ dyadicCeilApprox n τ ω := by
  intro ω
  let c : NNReal := (2 : NNReal) ^ n
  let x : ℝ := ((c * τ ω : NNReal) : ℝ)
  have hpow : (2 : NNReal) ^ (n + 1) = c * 2 := pow_succ 2 n
  have hx : (((c * 2) * τ ω : NNReal) : ℝ) = x + x := by
    simp only [x, NNReal.coe_mul, NNReal.coe_ofNat]
    ring
  have hceil : (Nat.ceil (x + x) : NNReal) ≤
      (Nat.ceil x : NNReal) + (Nat.ceil x : NNReal) := by
    exact_mod_cast Nat.ceil_add_le x x
  change (Nat.ceil ((((2 : NNReal) ^ (n + 1)) * τ ω : NNReal) : ℝ) : NNReal) /
      (2 : NNReal) ^ (n + 1) ≤ (Nat.ceil x : NNReal) / c
  rw [hpow, hx, div_mul_eq_div_div, div_le_iff₀ (by norm_num : (0 : NNReal) < 2), mul_two,
    ← add_div]
  exact div_le_div_of_nonneg_right hceil zero_le

/-- The dyadic ceiling approximations form a decreasing family under
pointwise order. -/
lemma dyadicCeilApprox_antitone
    (τ : Ω → NNReal) :
    Antitone fun n ↦ dyadicCeilApprox n τ := by
  intro n m hnm ω
  induction hnm with
  | refl =>
      exact le_rfl
  | @step k hnk ih =>
      exact le_trans (dyadicCeilApprox_succ_le k τ ω) ih

/-- Every dyadic ceiling approximation has countable range. -/
lemma dyadicCeilApprox_countableRange (n : ℕ) (τ : Ω → NNReal) :
    (Set.range fun ω ↦ (dyadicCeilApprox n τ ω : ENNReal)).Countable := by
  refine
    ((Set.countable_range
      fun k : ℕ ↦ ((((k : NNReal) / ((2 : NNReal) ^ n)) : NNReal) : ENNReal))).mono ?_
  rintro _ ⟨ω, rfl⟩
  refine ⟨Nat.ceil ((((2 : NNReal) ^ n) * τ ω : NNReal) : ℝ), ?_⟩
  simp [dyadicCeilApprox]

/-- On the event `{σ ≤ t}`, the buffered dyadic event
`{σⁿ ≤ t + (n + 1)⁻¹}` is automatic. -/
private lemma dyadicEvent_inter_le_buffer_eq
    (n : ℕ) (σ : Ω → NNReal) (s : Set Ω) (t : NNReal) :
    s ∩ {ω | (σ ω : ENNReal) ≤ t} =
      (s ∩ {ω | (σ ω : ENNReal) ≤ t}) ∩
        {ω | (dyadicCeilApprox n σ ω : ENNReal) ≤ t + ((n + 1 : ℕ) : NNReal)⁻¹} := by
  ext ω
  constructor
  · intro hω
    refine ⟨hω, ?_⟩
    have hσ_le_t : σ ω ≤ t := by
      exact_mod_cast hω.2
    -- Proof comment: the dyadic ceiling stays within one mesh of `σ`, and that mesh is at most
    -- `(n + 1)⁻¹`.
    have hbuffer :
        dyadicCeilApprox n σ ω ≤ t + ((n + 1 : ℕ) : NNReal)⁻¹ := by
      calc
        dyadicCeilApprox n σ ω ≤ σ ω + ((2 : NNReal) ^ n)⁻¹ :=
          dyadicCeilApprox_le_self_add_mesh n σ ω
        _ ≤ t + ((2 : NNReal) ^ n)⁻¹ := by
          simpa [add_comm, add_left_comm, add_assoc] using
            add_le_add_right hσ_le_t (((2 : NNReal) ^ n)⁻¹)
        _ ≤ t + ((n + 1 : ℕ) : NNReal)⁻¹ :=
          by
            simpa [add_comm, add_left_comm, add_assoc] using
              add_le_add_left (dyadicMesh_le_inv_succ n) t
    exact_mod_cast hbuffer
  · intro hω
    exact hω.1

variable [mΩ : MeasurableSpace Ω] {ℱ : Filtration NNReal mΩ}

/-- A set measurable in every dyadic stopping-time σ-algebra
already satisfies the event tests for `𝓕_σ`. -/
private lemma dyadicStoppingTimeMeasurableSpace_reverseInclusion
    {σ : Ω → NNReal}
    (hσ : IsStoppingTime ℱ fun ω ↦ (σ ω : ENNReal))
    [Filtration.IsRightContinuous ℱ]
    {s : Set Ω}
    (hs : ∀ n, MeasurableSet[(dyadicCeilApprox_isStoppingTime hσ n).measurableSpace] s)
    (t : NNReal) :
    MeasurableSet[ℱ t] (s ∩ {ω | (σ ω : ENNReal) ≤ t}) := by
  let A : Set Ω := s ∩ {ω | (σ ω : ENNReal) ≤ t}
  have hA_meas_stage :
      ∀ n, MeasurableSet[ℱ (t + ((n + 1 : ℕ) : NNReal)⁻¹)] A := by
    intro n
    let hσn : IsStoppingTime ℱ fun ω ↦ (dyadicCeilApprox n σ ω : ENNReal) :=
      dyadicCeilApprox_isStoppingTime hσ n
    let c : NNReal := t + ((n + 1 : ℕ) : NNReal)⁻¹
    have hσ_le_σn :
        (fun ω ↦ (σ ω : ENNReal)) ≤ fun ω ↦ (dyadicCeilApprox n σ ω : ENNReal) := by
      intro ω
      change (σ ω : ENNReal) ≤ (dyadicCeilApprox n σ ω : ENNReal)
      exact_mod_cast self_le_dyadicCeilApprox n σ ω
    have hσ_event : MeasurableSet[hσn.measurableSpace] {ω | (σ ω : ENNReal) ≤ t} := by
      -- Proof comment: `{σ ≤ t}` is measurable already in `𝓕_σ`, hence also in every larger
      -- dyadic stopping-time σ-algebra `𝓕_{σⁿ}`.
      exact
        (hσ.measurableSpace_mono hσn hσ_le_σn) _
          (hσ.measurableSet_le' t)
    have hA_meas_sigma : MeasurableSet[hσn.measurableSpace] A := by
      -- Proof comment: combine the stagewise measurability of `s` with the stopping event
      -- `{σ ≤ t}`.
      exact (hs n).inter hσ_event
    have hA_eq :
        A = A ∩ {ω | (dyadicCeilApprox n σ ω : ENNReal) ≤ c} := by
      -- Proof comment: rewrite the fixed event into the normal form expected by
      -- `measurableSet_inter_le_const_iff`.
      simpa [A, c] using dyadicEvent_inter_le_buffer_eq n σ s t
    have hA_meas_min :
        MeasurableSet[(hσn.min_const c).measurableSpace]
          (A ∩ {ω | (dyadicCeilApprox n σ ω : ENNReal) ≤ c}) := by
      have hA_meas_buffer :
          MeasurableSet[hσn.measurableSpace]
            (A ∩ {ω | (dyadicCeilApprox n σ ω : ENNReal) ≤ c}) := by
        exact hA_eq ▸ hA_meas_sigma
      exact (hσn.measurableSet_inter_le_const_iff A c).1 hA_meas_buffer
    have hA_meas_det :
        MeasurableSet[ℱ c] (A ∩ {ω | (dyadicCeilApprox n σ ω : ENNReal) ≤ c}) := by
      -- Proof comment: the bounded stopping time `σⁿ ∧ c` takes values below the deterministic
      -- horizon `c`, so its σ-algebra sits inside `𝓕_c`.
      exact
        ((hσn.min_const c).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _) _
          hA_meas_min
    -- Proof comment: after transport to `𝓕_c`, remove the redundant buffered event.
    rw [hA_eq]
    exact hA_meas_det
  have hA_meas_iInf :
      MeasurableSet[(⨅ n : ℕ, ℱ (t + ((n + 1 : ℕ) : NNReal)⁻¹))] A := by
    rw [MeasurableSpace.measurableSet_iInf]
    exact hA_meas_stage
  -- Proof comment: right continuity identifies the deterministic infimum with `𝓕_t`.
  rw [filtration_iInf_add_inv_succ_eq t] at hA_meas_iInf
  exact hA_meas_iInf

/-- The dyadic stopping-time σ-algebras decrease to `𝓕_σ` along a
right-continuous filtration. -/
lemma dyadicCeilApprox_measurableSpace_iInf_eq
    {σ : Ω → NNReal}
    (hσ : IsStoppingTime ℱ fun ω ↦ (σ ω : ENNReal))
    [Filtration.IsRightContinuous ℱ] :
    (⨅ n : ℕ, (dyadicCeilApprox_isStoppingTime hσ n).measurableSpace) = hσ.measurableSpace := by
  refine le_antisymm ?_ ?_
  · intro s hs
    rw [MeasurableSpace.measurableSet_iInf] at hs
    rw [hσ.measurableSet]
    refine ⟨(hs 0).1, ?_⟩
    intro t
    -- Test the fixed event `s ∩ {σ ≤ t}` at each deterministic stage.
    exact dyadicStoppingTimeMeasurableSpace_reverseInclusion hσ hs t
  · -- Proof comment: each dyadic ceiling dominates `σ`, so `𝓕_σ` is contained in every
    -- dyadic stopping-time σ-algebra `𝓕_{σⁿ}`.
    refine le_iInf fun n ↦ ?_
    have hσ_le_σn :
        (fun ω ↦ (σ ω : ENNReal)) ≤ fun ω ↦ (dyadicCeilApprox n σ ω : ENNReal) := by
      intro ω
      change (σ ω : ENNReal) ≤ (dyadicCeilApprox n σ ω : ENNReal)
      exact_mod_cast self_le_dyadicCeilApprox n σ ω
    exact hσ.measurableSpace_mono (dyadicCeilApprox_isStoppingTime hσ n) hσ_le_σn

/-- The stopping-time `σ`-algebras of the dyadic ceiling approximations form a decreasing
family. -/
lemma dyadicCeilApprox_measurableSpace_antitone
    {σ : Ω → NNReal}
    (hσ : IsStoppingTime ℱ fun ω ↦ (σ ω : ENNReal)) :
    Antitone fun n ↦ (dyadicCeilApprox_isStoppingTime hσ n).measurableSpace := by
  intro n m hnm
  have hmn' :
      (fun ω ↦ (dyadicCeilApprox m σ ω : ENNReal)) ≤
        fun ω ↦ (dyadicCeilApprox n σ ω : ENNReal) := by
    intro ω
    exact
      show (dyadicCeilApprox m σ ω : ENNReal) ≤ (dyadicCeilApprox n σ ω : ENNReal) by
        exact_mod_cast (dyadicCeilApprox_antitone σ hnm ω)
  -- Proof comment: finer dyadic ceilings are smaller stopping times, hence generate smaller
  -- stopping-time `σ`-algebras.
  exact
    (dyadicCeilApprox_isStoppingTime hσ m).measurableSpace_mono
      (dyadicCeilApprox_isStoppingTime hσ n)
      hmn'

end ProbabilityTheory
