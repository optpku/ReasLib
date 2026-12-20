/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.PolarSet
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Lp
public import ReasLib.Data.ENNReal.Holder
import ReasLib.Analysis.Normed.Lp.Dual

/-!
# Polars of coordinate ℓᵖ balls

For a finite real coordinate space and `1 ≤ p`, the maximum of the inner
product with `y` over the closed ℓᵖ unit ball is the ℓᵠ norm of `y`, where
`q = p.conjExponent`. The height-one polar is therefore the closed ℓᵠ unit
ball. The result includes the exponents one and infinity.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces*, Chapter 7.
-/

open scoped ENNReal InnerProductSpace

namespace Set

/-- For `1 ≤ p`, the greatest value of `⟪x, y⟫_ℝ` over the Euclidean coordinate `ℓ^p`
closed unit ball is the coordinate `ℓ^q` norm of `y`, where `q = p.conjExponent`. -/
public theorem isGreatest_inner_image_lpClosedUnitBall
    {N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (y : EuclideanSpace ℝ (Fin N)) :
    IsGreatest ((fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x, y⟫_ℝ) '' lpClosedUnitBall N p)
      (EuclideanSpace.lpNorm N p.conjExponent y) := by
  let coord := EuclideanSpace.equiv (Fin N) ℝ
  have hpair (x : EuclideanSpace ℝ (Fin N)) :
      lpPairingDual p (coord y) (WithLp.toLp p (coord x)) = ⟪x, y⟫_ℝ := by
    rw [lpPairingDual_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    exact dotProduct_comm _ _
  have himage :
      lpPairingDual p (coord y) '' Metric.closedBall (0 : WithLp p (Fin N → ℝ)) 1 =
        (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x, y⟫_ℝ) '' lpClosedUnitBall N p := by
    ext r
    constructor
    · rintro ⟨z, hz, rfl⟩
      let x := coord.symm (WithLp.ofLp z)
      have hcoord : coord x = WithLp.ofLp z := coord.apply_symm_apply _
      refine ⟨x, mem_lpClosedUnitBall_iff.mpr ?_, ?_⟩
      · change ‖WithLp.toLp p (coord x)‖ ≤ 1
        rw [hcoord, WithLp.toLp_ofLp]
        exact mem_closedBall_zero_iff.mp hz
      · have h := (hpair x).symm
        rw [hcoord, WithLp.toLp_ofLp] at h
        exact h
    · rintro ⟨x, hx, rfl⟩
      refine ⟨WithLp.toLp p (coord x), mem_closedBall_zero_iff.mpr ?_, hpair x⟩
      exact mem_lpClosedUnitBall_iff.mp hx
  have hgreatest := dualNorm_isGreatest_on_closedBall (lpPairingDual p (coord y))
  rw [himage, dualNorm_lpPairingDual_eq_conjExponent_lp_norm] at hgreatest
  exact hgreatest

/-- For `1 ≤ p`, the polar set of the Euclidean coordinate `ℓ^p` closed unit ball
is the `ℓ^q` closed unit ball, where `q = p.conjExponent`. Equivalently, it consists
of the vectors with coordinate `ℓ^q` norm at most `1`. -/
public theorem polarSet_lpClosedUnitBall_eq_conj_unitBall
    (N : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (lpClosedUnitBall N p)ᵒ⊙ = lpClosedUnitBall N p.conjExponent := by
  ext y
  rw [mem_polarSet_iff_forall_inner_le_one, mem_lpClosedUnitBall_iff]
  have hgreatest := isGreatest_inner_image_lpClosedUnitBall p y
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := hgreatest.1
    exact hxy ▸ hy x hx
  · intro hy x hx
    have hupper : ⟪x, y⟫_ℝ ≤ EuclideanSpace.lpNorm N p.conjExponent y :=
      hgreatest.2 (mem_image_of_mem _ hx)
    exact hupper.trans hy

end Set
