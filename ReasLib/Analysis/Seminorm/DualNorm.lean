/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Seminorm.Separated
public import Mathlib.Analysis.InnerProductSpace.Basic
import ReasLib.Analysis.InnerProductSpace.ClosedBall

/-!
# Dual norms from separated seminorms

The dual norm of a vector in a finite-dimensional real inner-product space
is the supremum of its inner product pairing over the closed unit ball of
a separated seminorm. This supremum is attained. The pairing obeys the
primal–dual norm inequality, and the dual norm agrees with the ambient norm
when the primal seminorm is induced by that norm.

The module gives comparison and triangle inequalities and uses a maximizing
vector to construct a displacement with a quadratic descent bound. The
underlying real-valued supremum is also defined in arbitrary dimension,
where an unbounded pairing image has supremum zero by convention.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapters 2 and 7.
-/

public section

universe u

noncomputable section

namespace Seminorm

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real supremum of the inner products with `g` over the closed unit ball of a
separated seminorm `p`. The real supremum convention gives zero when the pairing image
is unbounded above. -/
abbrev dualNormSup (p : Seminorm ℝ E) [p.IsNorm] (g : E) : ℝ :=
  sSup ((fun x : E ↦ inner ℝ g x) '' p.closedBall 0 1)

/-- The real support value of the closed `p`-unit ball is the supremum of the pairings with
vectors satisfying `p x ≤ 1`. -/
theorem dualNormSup_apply (p : Seminorm ℝ E) [p.IsNorm] (g : E) :
    p.dualNormSup g = sSup ((fun x : E ↦ inner ℝ g x) '' {x | p x ≤ 1}) := by
  rw [dualNormSup, p.closedBall_zero_eq]

/-- The pairing image of the closed `p`-unit ball is bounded above, so `p.dualNorm g` is a
genuine real supremum. -/
private theorem bddAbove_innerImage_closedBall
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] (g : E) :
    BddAbove ((fun x : E ↦ inner ℝ g x) '' p.closedBall 0 1) := by
  obtain ⟨C, hC_pos, hnorm_le⟩ := p.exists_norm_le_mul
  refine ⟨‖g‖ * C, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  have hy_norm : ‖y‖ ≤ C := by
    have hpy : p y ≤ 1 := by
      simpa [Seminorm.mem_closedBall_zero] using hy
    calc
      ‖y‖ ≤ C * p y := hnorm_le y
      _ ≤ C * 1 := by
        gcongr
      _ = C := by
        ring
  calc
    inner ℝ g y ≤ ‖g‖ * ‖y‖ := real_inner_le_norm _ _
    _ ≤ ‖g‖ * C := by
      gcongr

/-- The dual norm of a vector is the support function of the closed unit ball of the
separated seminorm. In finite dimension the pairing is bounded above on this ball. -/
@[expose] def dualNorm (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] (g : E) : ℝ :=
  p.dualNormSup g

end

end Seminorm

namespace SeminormDualNorm

/- Notation for the dual norm induced by a separated seminorm `p`. -/
scoped notation:max "‖" g "‖[" p ",*]" => Seminorm.dualNorm p g

end SeminormDualNorm

open scoped SeminormDualNorm

namespace Seminorm

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual norm is the supremum of the pairing over all vectors satisfying `p x ≤ 1`. -/
theorem dualNorm_apply (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] (g : E) :
    ‖g‖[p,*] = sSup ((fun x : E ↦ inner ℝ g x) '' {x | p x ≤ 1}) :=
  p.dualNormSup_apply g

/-- The dual norm induced by a separated seminorm on a finite-dimensional real inner-product
space is nonnegative, since the pairing with zero is attained in the closed unit ball. -/
theorem dualNorm_nonneg (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] (g : E) :
    0 ≤ ‖g‖[p,*] := by
  rw [dualNorm]
  exact le_csSup (p.bddAbove_innerImage_closedBall g)
    ⟨0, by simp, by simp⟩

/-- In a finite-dimensional real inner-product space, the dual norm induced by the ambient
norm seminorm agrees with the ambient norm. -/
theorem dualNorm_normSeminorm_eq_norm [FiniteDimensional ℝ E] (s : E) :
    ‖s‖[normSeminorm ℝ E,*] = ‖s‖ := by
  rw [dualNorm_apply]
  have hball : {x : E | (normSeminorm ℝ E) x ≤ 1} = Metric.closedBall (0 : E) 1 := by
    ext x
    simp [Metric.mem_closedBall, dist_eq_norm, coe_normSeminorm]
  rw [hball]
  exact sSup_real_inner_closedUnitBall_eq_norm s

/-- On a finite-dimensional real inner-product space, the dual norm of a separated seminorm is
bounded by a positive constant multiple of the ambient norm. -/
theorem exists_dualNorm_le_mul_norm (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] :
    ∃ C > 0, ∀ g : E, ‖g‖[p,*] ≤ C * ‖g‖ := by
  obtain ⟨C, hC_pos, hnorm_le⟩ := p.exists_norm_le_mul
  refine ⟨C, hC_pos, ?_⟩
  intro g
  rw [dualNorm_apply]
  refine csSup_le ?_ ?_
  · exact ⟨0, ⟨0, by simp, by simp⟩⟩
  · rintro y ⟨u, hu, rfl⟩
    have hpu : p u ≤ 1 := hu
    have hu_norm : ‖u‖ ≤ C := by
      calc
        ‖u‖ ≤ C * p u := hnorm_le u
        _ ≤ C * 1 := by
          gcongr
        _ = C := by
          ring
    calc
      inner ℝ g u ≤ ‖g‖ * ‖u‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * C := by
        gcongr
      _ = C * ‖g‖ := by
        ring

/-- The dual pairing is bounded by the product of a separated seminorm and its dual norm. -/
theorem inner_le_dualNorm_mul (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm]
    (x g : E) :
    inner ℝ g x ≤ ‖g‖[p,*] * p x := by
  by_cases hx : x = 0
  · simp [hx, map_zero p]
  · have hpx_pos : 0 < p x := map_pos_of_ne_zero p hx
    let y : E := (p x)⁻¹ • x
    have hy_norm : p y = 1 := by
      simpa [y, Real.norm_of_nonneg (inv_nonneg.mpr hpx_pos.le),
        inv_mul_cancel₀ hpx_pos.ne'] using
        (map_smul_eq_mul p (p x)⁻¹ x)
    have hy_ball : y ∈ p.closedBall 0 1 := by
      rw [Seminorm.mem_closedBall_zero]
      exact hy_norm.le
    have hy_le : inner ℝ g y ≤ ‖g‖[p,*] := by
      rw [dualNorm]
      exact le_csSup (p.bddAbove_innerImage_closedBall g) ⟨y, hy_ball, rfl⟩
    have hx_eq : p x • y = x := by
      simp [y, smul_smul, hpx_pos.ne']
    calc
      inner ℝ g x = inner ℝ g (p x • y) := by rw [hx_eq]
      _ = p x * inner ℝ g y := by rw [real_inner_smul_right]
      _ ≤ p x * ‖g‖[p,*] := mul_le_mul_of_nonneg_left hy_le hpx_pos.le
      _ = ‖g‖[p,*] * p x := by ring

/-- The absolute value of the inner-product pairing is bounded by the product of the
primal seminorm of `x` and the dual norm of `g`. -/
theorem abs_inner_le_dualNorm_mul [CompleteSpace E] [FiniteDimensional ℝ E]
    {p : Seminorm ℝ E} [p.IsNorm] (x g : E) :
    |inner ℝ g x| ≤ ‖g‖[p,*] * p x := by
  refine abs_le.mpr ⟨?_, inner_le_dualNorm_mul p x g⟩
  exact neg_le.mp (by
    simpa only [inner_neg_right, map_neg_eq_map] using inner_le_dualNorm_mul p (-x) g)

/-- A uniform upper bound on the inner-product pairing with `g` on the closed primal
unit ball is an upper bound on the dual norm of `g`. -/
theorem dualNorm_le_of_unit_ball_pairing_bound [CompleteSpace E] [FiniteDimensional ℝ E]
    {p : Seminorm ℝ E} [p.IsNorm] {g : E} {C : ℝ}
    (hC : ∀ u : E, p u ≤ 1 → inner ℝ g u ≤ C) :
    ‖g‖[p,*] ≤ C := by
  rw [dualNorm_apply]
  refine csSup_le ⟨0, ⟨0, by simp, by simp⟩⟩ ?_
  rintro y ⟨u, hu, rfl⟩
  exact hC u hu

/-- An upper comparison of the primal seminorm with the ambient norm gives a lower comparison
of the dual norm with the ambient norm, using the same positive constant. -/
theorem norm_le_mul_dualNorm_of_le_mul_norm
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ x : E, p x ≤ C * ‖x‖) :
    ∀ g : E, ‖g‖ ≤ C * ‖g‖[p,*] := by
  intro g
  by_cases hg : g = 0
  · rw [hg, norm_zero]
    exact mul_nonneg hC_pos.le (p.dualNorm_nonneg 0)
  · apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hg)
    calc
      ‖g‖ * ‖g‖ = inner ℝ g g := by rw [real_inner_self_eq_norm_mul_norm]
      _ ≤ ‖g‖[p,*] * p g := p.inner_le_dualNorm_mul g g
      _ ≤ ‖g‖[p,*] * (C * ‖g‖) :=
        mul_le_mul_of_nonneg_left (hC g) (p.dualNorm_nonneg g)
      _ = (C * ‖g‖[p,*]) * ‖g‖ := by ring

/-- The inner-product pairing attains the dual norm at a maximizer on the closed primal unit ball. -/
theorem dualNorm_attained_on_closedBall
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] (g : E) :
    ∃ u ∈ p.closedBall 0 1,
      inner ℝ g u = ‖g‖[p,*] ∧
      IsMaxOn (fun v : E ↦ inner ℝ g v) (p.closedBall 0 1) u := by
  obtain ⟨D, hD_pos, hD⟩ := p.exists_norm_le_mul
  have hp_cont : Continuous p := p.continuous_of_finiteDimensional
  have hclosed : IsClosed (p.closedBall 0 1) := by
    rw [p.closedBall_zero_eq_preimage_closedBall]
    exact IsClosed.preimage hp_cont Metric.isClosed_closedBall
  have hsubset : p.closedBall 0 1 ⊆ Metric.closedBall (0 : E) D := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    have hpu : p u ≤ 1 := by
      simpa [Seminorm.mem_closedBall_zero] using hu
    calc
      ‖u‖ ≤ D * p u := hD u
      _ ≤ D * 1 := by
        gcongr
      _ = D := by ring
  have hcompact : IsCompact (p.closedBall 0 1) :=
    (isCompact_closedBall (0 : E) D).of_isClosed_subset hclosed hsubset
  have hnonempty : (p.closedBall 0 1).Nonempty := by
    exact ⟨0, by simpa [Seminorm.mem_closedBall_zero]⟩
  have hcont : ContinuousOn (fun v : E ↦ inner ℝ g v) (p.closedBall 0 1) := by
    simpa using (continuous_const.inner continuous_id).continuousOn
  obtain ⟨u, hu, huMax⟩ := hcompact.exists_isMaxOn hnonempty hcont
  have himage_bdd :
      BddAbove ((fun v : E ↦ inner ℝ g v) '' p.closedBall 0 1) :=
    (hcompact.image (continuous_const.inner continuous_id)).bddAbove
  have himage_nonempty :
      ((fun v : E ↦ inner ℝ g v) '' p.closedBall 0 1).Nonempty := by
    exact ⟨inner ℝ g 0, ⟨0, by simpa [Seminorm.mem_closedBall_zero], by simp⟩⟩
  have hsup_le :
      sSup ((fun v : E ↦ inner ℝ g v) '' p.closedBall 0 1) ≤ inner ℝ g u := by
    refine csSup_le himage_nonempty ?_
    rintro t ⟨v, hv, rfl⟩
    exact huMax hv
  have hu_le :
      inner ℝ g u ≤ sSup ((fun v : E ↦ inner ℝ g v) '' p.closedBall 0 1) := by
    exact le_csSup himage_bdd ⟨u, hu, rfl⟩
  refine ⟨u, hu, ?_, huMax⟩
  rw [Seminorm.dualNorm]
  exact le_antisymm hu_le hsup_le

/-- The dual norm is invariant under negation. -/
theorem dualNorm_neg_eq
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] (g : E) :
    ‖-g‖[p,*] = ‖g‖[p,*] := by
  have hle : ‖-g‖[p,*] ≤ ‖g‖[p,*] := by
    obtain ⟨u, hu, hu_eq, _⟩ := dualNorm_attained_on_closedBall p (-g)
    have hneg_mem : -u ∈ p.closedBall 0 1 := by
      simpa [Seminorm.mem_closedBall_zero, map_neg_eq_map] using hu
    have hpu : p (-u) ≤ 1 := by
      simpa [Seminorm.mem_closedBall_zero] using hneg_mem
    have hinner :
        inner ℝ (-g) u ≤ ‖g‖[p,*] := by
      calc
        inner ℝ (-g) u = inner ℝ g (-u) := by simp
        _ ≤ ‖g‖[p,*] * p (-u) := Seminorm.inner_le_dualNorm_mul p (-u) g
        _ ≤ ‖g‖[p,*] := by
              have hnonneg := dualNorm_nonneg p g
              nlinarith
    simpa [hu_eq] using hinner
  have hge : ‖g‖[p,*] ≤ ‖-g‖[p,*] := by
    obtain ⟨u, hu, hu_eq, _⟩ := dualNorm_attained_on_closedBall p g
    have hneg_mem : -u ∈ p.closedBall 0 1 := by
      simpa [Seminorm.mem_closedBall_zero, map_neg_eq_map] using hu
    have hpu : p (-u) ≤ 1 := by
      simpa [Seminorm.mem_closedBall_zero] using hneg_mem
    have hinner :
        inner ℝ g u ≤ ‖-g‖[p,*] := by
      calc
        inner ℝ g u = inner ℝ (-g) (-u) := by simp
        _ ≤ ‖-g‖[p,*] * p (-u) := Seminorm.inner_le_dualNorm_mul p (-u) (-g)
        _ ≤ ‖-g‖[p,*] := by
              have hnonneg := dualNorm_nonneg p (-g)
              nlinarith
    simpa [hu_eq] using hinner
  exact le_antisymm hle hge

/-- The dual norm satisfies the triangle inequality. -/
theorem dualNorm_add_le
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] (g h : E) :
    ‖g + h‖[p,*] ≤ ‖g‖[p,*] + ‖h‖[p,*] := by
  obtain ⟨u, hu, hu_eq, _⟩ := dualNorm_attained_on_closedBall p (g + h)
  have hpu : p u ≤ 1 := by
    simpa [Seminorm.mem_closedBall_zero] using hu
  have hg_le : inner ℝ g u ≤ ‖g‖[p,*] := by
    calc
      inner ℝ g u ≤ ‖g‖[p,*] * p u := Seminorm.inner_le_dualNorm_mul p u g
      _ ≤ ‖g‖[p,*] := by
            have hnonneg := dualNorm_nonneg p g
            nlinarith
  have hh_le : inner ℝ h u ≤ ‖h‖[p,*] := by
    calc
      inner ℝ h u ≤ ‖h‖[p,*] * p u := Seminorm.inner_le_dualNorm_mul p u h
      _ ≤ ‖h‖[p,*] := by
            have hnonneg := dualNorm_nonneg p h
            nlinarith
  calc
    ‖g + h‖[p,*] = inner ℝ (g + h) u := hu_eq.symm
    _ = inner ℝ g u + inner ℝ h u := by rw [inner_add_left]
    _ ≤ ‖g‖[p,*] + ‖h‖[p,*] := add_le_add hg_le hh_le

/-- The dual norm of a difference is controlled by the two intermediate
dual norms. -/
theorem dualNorm_sub_le_add
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] (x y z : E) :
    ‖x - y‖[p,*] ≤ ‖x - z‖[p,*] + ‖y - z‖[p,*] := by
  calc
    ‖x - y‖[p,*] = ‖(x - z) + (z - y)‖[p,*] := by congr 1; abel
    _ ≤ ‖x - z‖[p,*] + ‖z - y‖[p,*] := dualNorm_add_le p (x - z) (z - y)
    _ = ‖x - z‖[p,*] + ‖y - z‖[p,*] := by
          rw [show z - y = -(y - z) by abel, dualNorm_neg_eq p (y - z)]

/-- For a positive coefficient `L`, there is a displacement whose quadratic model value
is at most `-(2L)⁻¹ ‖g‖[p,*]²`. -/
theorem exists_quadratic_model_le_neg_dualNorm_sq
    (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm] {L : NNReal} (g : E) (hL : 0 < L) :
    ∃ d : E,
      inner ℝ g d + ((L : ℝ) / 2) * (p d) ^ (2 : ℕ) ≤
        -(1 / (2 * (L : ℝ))) * (‖g‖[p,*]) ^ (2 : ℕ) := by
  obtain ⟨u, hu, hu_eq, _⟩ := dualNorm_attained_on_closedBall p g
  let a : ℝ := ‖g‖[p,*] / (L : ℝ)
  let d : E := -(a • u)
  refine ⟨d, ?_⟩
  have hLr : 0 < (L : ℝ) := by
    exact_mod_cast hL
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (dualNorm_nonneg p g) hLr.le
  have hpu : p u ≤ 1 := by
    simpa [Seminorm.mem_closedBall_zero] using hu
  have hpd_le : p d ≤ a := by
    calc
      p d = p (a • u) := by
        dsimp [d]
        simp [map_neg_eq_map]
      _ = |a| * p u := by
        simpa [Real.norm_eq_abs] using (map_smul_eq_mul p a u)
      _ = a * p u := by
        rw [abs_of_nonneg ha_nonneg]
      _ ≤ a * 1 := by
        gcongr
      _ = a := by ring
  have hinner_eq : inner ℝ g d = -a * ‖g‖[p,*] := by
    calc
      inner ℝ g d = inner ℝ g (-(a • u)) := by rfl
      _ = -(a * inner ℝ g u) := by
            rw [inner_neg_right, real_inner_smul_right]
      _ = -(a * ‖g‖[p,*]) := by rw [hu_eq]
      _ = -a * ‖g‖[p,*] := by ring
  have hsq_le : (p d) ^ (2 : ℕ) ≤ a ^ (2 : ℕ) := by
    nlinarith [hpd_le, apply_nonneg p d, ha_nonneg]
  have hquad_le :
      ((L : ℝ) / 2) * (p d) ^ (2 : ℕ) ≤ ((L : ℝ) / 2) * a ^ (2 : ℕ) := by
    have hcoef_nonneg : 0 ≤ (L : ℝ) / 2 := by
      positivity
    exact mul_le_mul_of_nonneg_left hsq_le hcoef_nonneg
  calc
    inner ℝ g d + ((L : ℝ) / 2) * (p d) ^ (2 : ℕ) ≤
        -a * ‖g‖[p,*] + ((L : ℝ) / 2) * a ^ (2 : ℕ) := by
          rw [hinner_eq]
          linarith
    _ = -(1 / (2 * (L : ℝ))) * (‖g‖[p,*]) ^ (2 : ℕ) := by
          dsimp [a]
          field_simp [hLr.ne']
          ring

end

end Seminorm

end
