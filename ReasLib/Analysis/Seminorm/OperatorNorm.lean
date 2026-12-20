/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Seminorm.DualNorm
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Operator norms induced by two seminorms

Independent separated seminorms on finite-dimensional real spaces give a source unit
ball and a transported target dual norm. For dual-valued maps, the induced operator
norm is also the supremum of evaluation over the product of the two closed unit balls.
Riesz postcomposition gives the inner-product formula for vector-valued maps, and
ambient norm seminorms recover the ordinary operator norm.
-/

public section

noncomputable section

open InnerProductSpace
open scoped SeminormDualNorm

universe u v

namespace Seminorm

section

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [finiteE : FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (p : Seminorm ℝ E) [normP : IsNorm p]
variable (d : Seminorm ℝ F) [finiteF : FiniteDimensional ℝ F] [normD : IsNorm d]

include finiteE normP in
/-- For separated seminorms on finite-dimensional spaces, the transported `d*`-norm
image of the closed `p`-unit ball is bounded above. -/
private theorem bddAbove_primalDualOperatorNormImage
    (A : E →ₗ[ℝ] StrongDual ℝ F) :
    BddAbove ((fun x : E ↦ ‖(toDual ℝ F).symm (A x)‖[d,*]) '' p.closedBall 0 1) := by
  obtain ⟨Cp, hCp_pos, hp_norm_le⟩ := p.exists_norm_le_mul
  obtain ⟨Cd, hCd_pos, hd_dual_le⟩ := d.exists_dualNorm_le_mul_norm
  refine ⟨Cd * (‖A.toContinuousLinearMap‖ * Cp), ?_⟩
  rintro z ⟨x, hx, rfl⟩
  have hx_norm : ‖x‖ ≤ Cp := by
    have hpx : p x ≤ 1 := by
      simpa [Seminorm.mem_closedBall_zero] using hx
    calc
      ‖x‖ ≤ Cp * p x := hp_norm_le x
      _ ≤ Cp * 1 := by
        gcongr
      _ = Cp := by
        ring
  calc
    ‖(toDual ℝ F).symm (A x)‖[d,*] ≤ Cd * ‖(toDual ℝ F).symm (A x)‖ := hd_dual_le _
    _ = Cd * ‖A x‖ := by rw [← (toDual ℝ F).symm.norm_map]
    _ ≤ Cd * (‖A.toContinuousLinearMap‖ * ‖x‖) := by
      gcongr
      simpa using A.toContinuousLinearMap.le_opNorm x
    _ ≤ Cd * (‖A.toContinuousLinearMap‖ * Cp) := by
      gcongr
    _ = Cd * (‖A.toContinuousLinearMap‖ * Cp) := rfl

end

section

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The `p`-to-`d*` induced operator norm of `A` is the real supremum of its transported
target dual norm over the closed `p`-unit ball. The source and target seminorms are separated
and both spaces are finite dimensional. Composing a vector-valued map with
`InnerProductSpace.toDual` gives its dual-valued realization. When `p` and `d` are the ambient
norm seminorms, this induced norm agrees with the continuous linear operator norm. -/
@[expose] def primalDualOperatorNorm (p : Seminorm ℝ E) [FiniteDimensional ℝ E] [p.IsNorm]
    (d : Seminorm ℝ F) [FiniteDimensional ℝ F] [d.IsNorm]
    (A : E →ₗ[ℝ] StrongDual ℝ F) : ℝ :=
  sSup ((fun x : E ↦ ‖(toDual ℝ F).symm (A x)‖[d,*]) '' p.closedBall 0 1)

end

end Seminorm

namespace SeminormOperatorNorm

/- Notation for the `p`-to-`d*` induced operator norm. -/
scoped notation:max "‖" A "‖[" p " ⇀ " d ",*]" =>
  Seminorm.primalDualOperatorNorm p d A

end SeminormOperatorNorm

open scoped SeminormOperatorNorm

namespace Seminorm

section

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (p : Seminorm ℝ E) [IsNorm p]
variable (d : Seminorm ℝ F) [FiniteDimensional ℝ F] [IsNorm d]

/-- Expanding `‖A‖[p ⇀ d,*]` gives its defining supremum over the primal closed unit ball. -/
theorem primalDualOperatorNorm_def (A : E →ₗ[ℝ] StrongDual ℝ F) :
    ‖A‖[p ⇀ d,*] =
      sSup ((fun x : E ↦ ‖(toDual ℝ F).symm (A x)‖[d,*]) '' {x | p x ≤ 1}) := by
  simp [primalDualOperatorNorm, p.closedBall_zero_eq]

end

section

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [finiteE : FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (p : Seminorm ℝ E) [normP : IsNorm p]
variable (d : Seminorm ℝ F) [finiteF : FiniteDimensional ℝ F] [normD : IsNorm d]

omit finiteE in
/-- The transported `d*`-norm of `A x` is the support function of the closed
`d`-unit ball evaluated at `A x`. -/
private theorem dualNorm_slice_eq_sSup_pairing
    (A : E →ₗ[ℝ] StrongDual ℝ F) (x : E) :
    ‖(toDual ℝ F).symm (A x)‖[d,*] =
      sSup ((fun u : F ↦ A x u) '' {u | d u ≤ 1}) := by
  -- Rewrite the transported dual norm through the support-function formula on the `d`-unit ball.
  simpa [InnerProductSpace.toDual_symm_apply] using
    (Seminorm.dualNorm_apply d ((toDual ℝ F).symm (A x)))

omit finiteE in
/-- Every pairing value on the closed `d`-unit ball is bounded by the
corresponding slice dual norm. -/
private theorem pairing_le_dualNorm_slice
    (A : E →ₗ[ℝ] StrongDual ℝ F) (x : E) {u : F} (hu : d u ≤ 1) :
    A x u ≤ ‖(toDual ℝ F).symm (A x)‖[d,*] := by
  -- Convert the dual pairing into an inner product so the dual-norm estimate applies directly.
  calc
    A x u = inner ℝ ((toDual ℝ F).symm (A x)) u := by
      simp [InnerProductSpace.toDual_symm_apply]
    _ ≤ ‖(toDual ℝ F).symm (A x)‖[d,*] * d u :=
      Seminorm.inner_le_dualNorm_mul d u ((toDual ℝ F).symm (A x))
    _ ≤ ‖(toDual ℝ F).symm (A x)‖[d,*] * 1 := by
      have hdual_nonneg : 0 ≤ ‖(toDual ℝ F).symm (A x)‖[d,*] := by
        rw [Seminorm.dualNorm_apply]
        obtain ⟨C, hC_pos, hnorm_le⟩ := d.exists_norm_le_mul
        have himage_bdd :
            BddAbove
              ((fun v : F ↦ inner ℝ ((toDual ℝ F).symm (A x)) v) '' {v | d v ≤ 1}) := by
          refine ⟨‖(toDual ℝ F).symm (A x)‖ * C, ?_⟩
          rintro y ⟨v, hv, rfl⟩
          have hv_norm : ‖v‖ ≤ C := by
            calc
              ‖v‖ ≤ C * d v := hnorm_le v
              _ ≤ C * 1 := mul_le_mul_of_nonneg_left hv hC_pos.le
              _ = C := by ring
          calc
            inner ℝ ((toDual ℝ F).symm (A x)) v ≤
                ‖(toDual ℝ F).symm (A x)‖ * ‖v‖ := real_inner_le_norm _ _
            _ ≤ ‖(toDual ℝ F).symm (A x)‖ * C :=
              mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
        exact le_csSup
          himage_bdd
          ⟨0, by simp, by simp⟩
      exact mul_le_mul_of_nonneg_left hu hdual_nonneg
    _ = ‖(toDual ℝ F).symm (A x)‖[d,*] := by
      ring

include finiteE normP finiteF normD in
/-- The dual pairing values over the product of the closed `p`- and `d`-unit balls
are bounded above. -/
private theorem bddAbove_dualPairingImage
    (A : E →ₗ[ℝ] StrongDual ℝ F) :
    BddAbove ((fun xu : E × F ↦ A xu.1 xu.2) '' Set.prod {x | p x ≤ 1} {u | d u ≤ 1}) := by
  have hT_bdd :
      BddAbove ((fun x : E ↦ ‖(toDual ℝ F).symm (A x)‖[d,*]) '' {x | p x ≤ 1}) := by
    -- Reuse the boundedness of the defining operator-norm image.
    simpa [p.closedBall_zero_eq] using
      (bddAbove_primalDualOperatorNormImage (p := p) (d := d) A)
  refine ⟨sSup ((fun x : E ↦ ‖(toDual ℝ F).symm (A x)‖[d,*]) '' {x | p x ≤ 1}), ?_⟩
  rintro y ⟨⟨x, u⟩, hxu, rfl⟩
  rcases hxu with ⟨hx, hu⟩
  have hpair : A x u ≤ ‖(toDual ℝ F).symm (A x)‖[d,*] :=
    pairing_le_dualNorm_slice (d := d) A x hu
  have hslicemem :
      ‖(toDual ℝ F).symm (A x)‖[d,*] ∈
        ((fun x : E ↦ ‖(toDual ℝ F).symm (A x)‖[d,*]) '' {x | p x ≤ 1}) := by
    exact ⟨x, hx, rfl⟩
  exact hpair.trans (le_csSup hT_bdd hslicemem)

include finiteE normP finiteF normD in
/-- At a fixed point of the closed `p`-unit ball, the supremum of pairing values over
the closed `d`-unit ball is bounded by the supremum over both balls. -/
private theorem slice_sSup_le_global_dualPairing
    (A : E →ₗ[ℝ] StrongDual ℝ F) {x : E} (hx : p x ≤ 1) :
    sSup ((fun u : F ↦ A x u) '' {u | d u ≤ 1}) ≤
      sSup ((fun xu : E × F ↦ A xu.1 xu.2) '' Set.prod {x | p x ≤ 1} {u | d u ≤ 1}) := by
  have hS_bdd := bddAbove_dualPairingImage (p := p) (d := d) A
  have hslice_nonempty : ((fun u : F ↦ A x u) '' {u | d u ≤ 1}).Nonempty := by
    -- The zero vector lies in the dual unit ball, so each slice image is nonempty.
    exact ⟨A x 0, ⟨0, by simp, rfl⟩⟩
  refine csSup_le hslice_nonempty ?_
  rintro y ⟨u, hu, rfl⟩
  -- Embed each slice value into the global product image at the same `(x,u)`.
  exact le_csSup hS_bdd ⟨(x, u), ⟨hx, hu⟩, rfl⟩

/-- Expanding `d.dualNorm` inside `‖A‖[p ⇀ d,*]` yields the intrinsic two-ball dual-pairing
formula. -/
-- Proof sketch: unfold `primalDualOperatorNorm` and `Seminorm.dualNorm`, rewrite the inner
-- product via `toDual_symm_apply`, and identify the iterated supremum with the supremum over the
-- product set.
theorem primalDualOperatorNorm_eq_sSup_dualPairing (A : E →ₗ[ℝ] StrongDual ℝ F) :
    ‖A‖[p ⇀ d,*] =
      sSup ((fun xu : E × F ↦ A xu.1 xu.2) ''
        Set.prod {x | p x ≤ 1} {u | d u ≤ 1}) := by
  rw [primalDualOperatorNorm_def]
  set T : Set ℝ := ((fun x : E ↦ ‖(toDual ℝ F).symm (A x)‖[d,*]) '' {x | p x ≤ 1}) with hTdef
  set S : Set ℝ := ((fun xu : E × F ↦ A xu.1 xu.2) '' Set.prod {x | p x ≤ 1} {u | d u ≤ 1})
    with hSdef
  have hT_bdd : BddAbove T := by
    -- The defining image for `‖A‖[p ⇀ d,*]` is already known to be bounded above.
    simpa [hTdef, p.closedBall_zero_eq] using
      (bddAbove_primalDualOperatorNormImage (p := p) (d := d) A)
  have hS_bdd : BddAbove S := by
    -- Transfer boundedness from slice norms to the global pairing image.
    simpa [hSdef] using (bddAbove_dualPairingImage (p := p) (d := d) A)
  have hT_nonempty : T.Nonempty := by
    -- The primal unit ball contains `0`, so the defining image is nonempty.
    rw [hTdef]
    exact ⟨‖(toDual ℝ F).symm (A 0)‖[d,*], ⟨0, by simp, rfl⟩⟩
  have hS_nonempty : S.Nonempty := by
    -- The product of the two unit balls also contains `(0,0)`.
    rw [hSdef]
    exact ⟨A 0 0, ⟨(0, 0), ⟨by simp, by simp⟩, rfl⟩⟩
  have hT_le : sSup T ≤ sSup S := by
    refine csSup_le hT_nonempty ?_
    rintro y hy
    rw [hTdef] at hy
    rcases hy with ⟨x, hx, rfl⟩
    -- Rewrite the slice norm as a slice supremum and compare that slice with the global image.
    change ‖(toDual ℝ F).symm (A x)‖[d,*] ≤ sSup S
    rw [dualNorm_slice_eq_sSup_pairing (d := d) A x]
    simpa [hSdef] using
      (slice_sSup_le_global_dualPairing (p := p) (d := d) A hx)
  have hS_le : sSup S ≤ sSup T := by
    refine csSup_le hS_nonempty ?_
    rintro y hy
    rw [hSdef] at hy
    rcases hy with ⟨⟨x, u⟩, hxu, rfl⟩
    rcases hxu with ⟨hx, hu⟩
    have hpair : A x u ≤ ‖(toDual ℝ F).symm (A x)‖[d,*] :=
      pairing_le_dualNorm_slice (d := d) A x hu
    have hslicemem : ‖(toDual ℝ F).symm (A x)‖[d,*] ∈ T := by
      rw [hTdef]
      exact ⟨x, hx, rfl⟩
    -- Each product-point value is bounded by its slice norm, which already lies in `T`.
    exact hpair.trans (le_csSup hT_bdd hslicemem)
  exact le_antisymm hT_le hS_le

/-- After Riesz postcomposition of a vector-valued map `A`, the induced norm is the supremum
of the inner products of `A x` with `u` over the closed `p`- and `d`-unit balls. -/
theorem primalDualOperatorNorm_toDual_eq_sSup_pairing (A : E →ₗ[ℝ] F) :
    ‖(toDual ℝ F).toLinearMap.comp A‖[p ⇀ d,*] =
      sSup ((fun xu : E × F ↦ inner ℝ (A xu.1) xu.2) ''
        Set.prod {x | p x ≤ 1} {u | d u ≤ 1}) := by
  simpa [toDual_apply_apply] using
    primalDualOperatorNorm_eq_sSup_dualPairing p d ((toDual ℝ F).toLinearMap.comp A)

end

end Seminorm

namespace Seminorm

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- In the ambient-norm case, `primalDualOperatorNorm` is the ordinary operator norm of the
associated continuous linear map into `StrongDual ℝ F`. -/
theorem primalDualOperatorNorm_normSeminorm_eq_opNorm (A : E →ₗ[ℝ] StrongDual ℝ F) :
    ‖A‖[normSeminorm ℝ E ⇀ normSeminorm ℝ F,*] =
      ‖A.toContinuousLinearMap‖ := by
  have hball_fun : (normSeminorm ℝ E).closedBall = Metric.closedBall := closedBall_normSeminorm ℝ E
  have hball : (normSeminorm ℝ E).closedBall 0 1 = Metric.closedBall (0 : E) 1 := by
    simp [hball_fun]
  simpa [primalDualOperatorNorm, hball, dualNorm_normSeminorm_eq_norm] using
    A.toContinuousLinearMap.sSup_unitClosedBall_eq_norm

/-- For an `F`-valued linear map, composing with `InnerProductSpace.toDual` turns the ambient-norm
specialization into the ordinary operator norm. -/
theorem primalDualOperatorNorm_toDual_normSeminorm_eq_opNorm (A : E →ₗ[ℝ] F) :
    ‖(toDual ℝ F).toLinearMap.comp A‖[normSeminorm ℝ E ⇀ normSeminorm ℝ F,*] =
      ‖A.toContinuousLinearMap‖ := by
  rw [primalDualOperatorNorm_normSeminorm_eq_opNorm]
  change ‖(toDual ℝ F).toContinuousLinearMap.comp A.toContinuousLinearMap‖ =
      ‖A.toContinuousLinearMap‖
  exact (toDual ℝ F).toLinearIsometry.norm_toContinuousLinearMap_comp

end Seminorm

end
