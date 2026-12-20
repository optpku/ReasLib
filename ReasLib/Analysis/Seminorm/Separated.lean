/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Separated real seminorms

`Seminorm.IsNorm` expresses that a seminorm vanishes only at zero.
This property is preserved under pullback along an injective linear map.
A centered closed ball of nonnegative radius is the dilation of the
closed unit ball by that radius, including at radius zero.

On a finite-dimensional real normed space, every seminorm is bounded
above by a positive multiple of the ambient norm and is continuous.
If the seminorm is separated, it also bounds the ambient norm up to
a positive constant.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*,
  Chapters 2 and 7.
-/

public section

universe u

open scoped BigOperators

namespace Seminorm

section

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A real seminorm is a norm when only the zero vector has seminorm zero. -/
class IsNorm (p : Seminorm ℝ E) : Prop where
  /-- The only vector with seminorm zero is the zero vector. -/
  eq_zero_of_map_eq_zero {x : E} : p x = 0 → x = 0

/-- Pulling back a separated real seminorm along an injective linear map gives a separated
seminorm on the domain. -/
theorem IsNorm.comp_of_injective {F : Type*} [AddCommGroup F] [Module ℝ F]
    {p : Seminorm ℝ E} (hp : p.IsNorm) (f : F →ₗ[ℝ] E) (hf : Function.Injective f) :
    (p.comp f).IsNorm := by
  refine ⟨fun {x} hx ↦ hf ?_⟩
  rw [f.map_zero]
  exact hp.eq_zero_of_map_eq_zero ((comp_apply p f x).symm.trans hx)

/-- A separated seminorm is strictly positive on every nonzero vector. -/
theorem map_pos_of_ne_zero (p : Seminorm ℝ E) [p.IsNorm] {x : E} (hx : x ≠ 0) :
    0 < p x := by
  have hpx_ne : p x ≠ 0 := fun hpx ↦ hx (IsNorm.eq_zero_of_map_eq_zero hpx)
  exact lt_of_le_of_ne (apply_nonneg p x) (Ne.symm hpx_ne)

open scoped Pointwise in
/-- For a separated real seminorm, its centered closed ball of nonnegative radius `γ`
is the dilation by `γ` of its centered closed unit ball. -/
theorem closedBall_zero_eq_smul_unitBall
    (p : Seminorm ℝ E) [Seminorm.IsNorm p] {γ : ℝ} (hγ : 0 ≤ γ) :
    p.closedBall 0 γ = γ • p.closedBall 0 1 := by
  by_cases hγ_zero : γ = 0
  · subst hγ_zero
    ext u
    constructor
    · intro hu
      have hu_zero : u = 0 := by
        exact Seminorm.IsNorm.eq_zero_of_map_eq_zero <|
          le_antisymm (by simpa [Seminorm.mem_closedBall_zero] using hu) (apply_nonneg p u)
      exact Set.mem_smul_set.2
        ⟨0, by simp, by simp [hu_zero]⟩
    · intro hu
      rcases Set.mem_smul_set.mp hu with ⟨v, hv, rfl⟩
      simp
  · have hγ_pos : 0 < ‖γ‖ := by
      exact norm_pos_iff.mpr hγ_zero
    calc
      p.closedBall 0 γ = p.closedBall 0 (‖γ‖ * 1) := by
        simp [Real.norm_of_nonneg hγ]
      _ = γ • p.closedBall 0 1 := by
        symm
        simpa [Real.norm_of_nonneg hγ] using
          (Seminorm.smul_closedBall_zero (p := p) (k := γ) (r := 1) hγ_pos)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ambient norm on a real normed vector space is a norm in the bundled seminorm sense. -/
instance instIsNormNormSeminorm : IsNorm (normSeminorm ℝ E) where
  eq_zero_of_map_eq_zero {x} hx := by
    exact norm_eq_zero.mp (by simpa using hx : ‖x‖ = 0)

end

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem le_coordinate_constant_mul_norm (p : Seminorm ℝ E) [FiniteDimensional ℝ E]
    (x : E) :
    p x ≤
      (∑ i, ‖((Module.finBasis ℝ E).coord i).toContinuousLinearMap‖ *
        p ((Module.finBasis ℝ E) i)) * ‖x‖ := by
  let b := Module.finBasis ℝ E
  change p x ≤ (∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)) * ‖x‖
  have hx : x = ∑ i, (b.repr x i) • b i := by
    exact (b.sum_repr x).symm
  have hsum :
      p (∑ i, (b.repr x i) • b i) ≤
        ∑ i, p ((b.repr x i) • b i) := by
    exact
      Finset.le_sum_of_subadditive p (by simp) (map_add_le_add p) Finset.univ
        (fun i ↦ (b.repr x i) • b i)
  calc
    p x = p (∑ i, (b.repr x i) • b i) := congrArg p hx
    _ ≤ ∑ i, p ((b.repr x i) • b i) := by
      simpa using hsum
    _ = ∑ i, |b.repr x i| * p (b i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      simpa [Real.norm_eq_abs] using
        (map_smul_eq_mul p (b.repr x i) (b i))
    _ ≤ ∑ i, (‖(b.coord i).toContinuousLinearMap‖ * p (b i)) * ‖x‖ := by
      exact Finset.sum_le_sum fun i _ ↦ by
        have hcoeff :
            |b.repr x i| ≤
              ‖(b.coord i).toContinuousLinearMap‖ * ‖x‖ := by
          simpa [Real.norm_eq_abs] using
            (b.coord i).toContinuousLinearMap.le_opNorm x
        have hpi_nonneg : 0 ≤ p (b i) := apply_nonneg p (b i)
        calc
          |b.repr x i| * p (b i) ≤
              (‖(b.coord i).toContinuousLinearMap‖ * ‖x‖) * p (b i) := by
            exact mul_le_mul_of_nonneg_right hcoeff hpi_nonneg
          _ = (‖(b.coord i).toContinuousLinearMap‖ * p (b i)) * ‖x‖ := by
            ring
    _ = (∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)) * ‖x‖ := by
      rw [← Finset.sum_mul]

/-- Every seminorm on a finite-dimensional real normed space is bounded above by
a positive multiple of the ambient norm. -/
theorem exists_le_mul_norm (p : Seminorm ℝ E) [FiniteDimensional ℝ E] :
    ∃ C > 0, ∀ x : E, p x ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let A : ℝ := ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)
  have hA : 0 ≤ A :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p (b i))
  refine ⟨A + 1, add_pos_of_nonneg_of_pos hA zero_lt_one, fun x ↦ ?_⟩
  exact (le_coordinate_constant_mul_norm p x).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x))

/-- Every seminorm on a finite-dimensional real normed space is continuous. -/
theorem continuous_of_finiteDimensional (p : Seminorm ℝ E) [FiniteDimensional ℝ E] :
    Continuous p := by
  obtain ⟨C, hC, hp⟩ := p.exists_le_mul_norm
  let c : NNReal := ⟨C, hC.le⟩
  refine Seminorm.continuous_of_le (q := c • normSeminorm ℝ E) ?_ ?_
  · change Continuous (fun x : E ↦ C * ‖x‖)
    exact continuous_const.mul continuous_norm
  · exact hp

/-- On a finite-dimensional real normed space, a separated seminorm controls the ambient
norm up to a positive constant. -/
theorem exists_norm_le_mul (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] :
    ∃ C > 0, ∀ x : E, ‖x‖ ≤ C * p x := by
  by_cases h0 : Module.finrank ℝ E = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x
    have hx : x = 0 := finrank_zero_iff_forall_zero.mp h0 x
    simp [hx]
  · let b := Module.finBasis ℝ E
    let C : ℝ := (∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)) + 1
    have hC_pos : 0 < C := by
      exact add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (apply_nonneg p (b i)))
        zero_lt_one
    have hp_ball : p.ball 0 1 ∈ nhds (0 : E) := by
      refine Filter.mem_of_superset
        (Metric.ball_mem_nhds (0 : E) (by positivity : 0 < C⁻¹)) ?_
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hy
      rw [Seminorm.mem_ball_zero]
      calc
        p y ≤ (∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i)) * ‖y‖ := by
          simpa [b] using le_coordinate_constant_mul_norm p y
        _ ≤ C * ‖y‖ := by
          dsimp [C]
          have hsum_le :
              ∑ i, ‖(b.coord i).toContinuousLinearMap‖ * p (b i) ≤ C := by
            exact le_add_of_nonneg_right zero_le_one
          exact mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _)
        _ < C * C⁻¹ := mul_lt_mul_of_pos_left hy hC_pos
        _ = 1 := by
          rw [mul_inv_cancel₀ hC_pos.ne']
    have hp_cont : Continuous p := Seminorm.continuous hp_ball
    let i0 : Fin (Module.finrank ℝ E) := ⟨0, Nat.pos_of_ne_zero h0⟩
    let u0 : E := ‖b i0‖⁻¹ • b i0
    have hu0 : u0 ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
      have hbi0_ne : b i0 ≠ 0 := b.ne_zero i0
      have hbi0_norm_pos : 0 < ‖b i0‖ := norm_pos_iff.mpr hbi0_ne
      dsimp [u0]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbi0_norm_pos.le),
        inv_mul_cancel₀ hbi0_norm_pos.ne']
    have hsphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere (0 : E) 1
    obtain ⟨u, hu, hu_min⟩ :=
      hsphere.exists_isMinOn ⟨u0, hu0⟩ hp_cont.continuousOn
    have hu_norm : ‖u‖ = 1 := by
      rwa [Metric.mem_sphere, dist_eq_norm, sub_zero] at hu
    have hu_ne : u ≠ 0 := by
      exact norm_ne_zero_iff.mp (by simp [hu_norm])
    have hpu_pos : 0 < p u := map_pos_of_ne_zero p hu_ne
    refine ⟨(p u)⁻¹, inv_pos.mpr hpu_pos, ?_⟩
    intro y
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let y' : E := ‖y‖⁻¹ • y
      have hy'_sphere : y' ∈ Metric.sphere (0 : E) 1 := by
        rw [Metric.mem_sphere, dist_eq_norm, sub_zero]
        dsimp [y']
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm_pos.le),
          inv_mul_cancel₀ hy_norm_pos.ne']
      have hu_le : p u ≤ p y' := (isMinOn_iff.mp hu_min) y' hy'_sphere
      have hy'_eq : p y' = ‖y‖⁻¹ * p y := by
        dsimp [y']
        rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm_pos.le)]
      have htmp : p u ≤ ‖y‖⁻¹ * p y := by
        simpa [hy'_eq] using hu_le
      have hmul : p u * ‖y‖ ≤ p y := by
        simpa [mul_comm] using (le_inv_mul_iff₀ hy_norm_pos).mp htmp
      exact (le_inv_mul_iff₀ hpu_pos).2 hmul

end

end Seminorm
