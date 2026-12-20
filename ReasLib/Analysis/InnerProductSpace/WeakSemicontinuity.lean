/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Semicontinuity.Basic
public import ReasLib.Analysis.InnerProductSpace.WeakConvergence
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import ReasLib.Analysis.InnerProductSpace.WeakTopology
import ReasLib.Topology.Semicontinuity.EReal

/-!
# Sequential weak lower semicontinuity

A real-valued functional is sequentially weakly lower semicontinuous if
its value at each weak limit is bounded above by the extended-real liminf
of its values along the sequence. Lower semicontinuity in the weak topology
implies this property, as does norm lower semicontinuity with convex
sublevel sets.

The norm, translated squared norms, and squared residuals of weakly
continuous maps satisfy the sequential property. Distance to a fixed point
of a real Hilbert space is lower semicontinuous in the weak topology.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapters 2 and 6.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 3.
-/

public section

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A functional `J : H → ℝ` is weakly lower semicontinuous if
`J fStar ≤ Filter.liminf (fun n ↦ (J (f n) : EReal)) Filter.atTop` whenever `f` converges
weakly to `fStar`; the ordinary sequence liminf is taken in
`EReal` to allow the value `+∞`. -/
def weakLowerSemicontinuous (J : H → ℝ) : Prop :=
  ∀ {f : ℕ → H} {fStar : H}, weakSeqTendsto f fStar →
    J fStar ≤ Filter.liminf (fun n ↦ (J (f n) : EReal)) Filter.atTop

/-- A functional `J : H → ℝ` is weakly lower semicontinuous if
`J fStar ≤ Filter.liminf (fun n ↦ (J (f n) : EReal)) Filter.atTop` whenever `f` converges weakly
to `fStar`; the ordinary sequence liminf is taken in `EReal` to allow
the value `+∞`. -/
theorem weakLowerSemicontinuous_iff {J : H → ℝ} :
    weakLowerSemicontinuous J ↔
      ∀ {f : ℕ → H} {fStar : H}, weakSeqTendsto f fStar →
        J fStar ≤ Filter.liminf (fun n ↦ (J (f n) : EReal)) Filter.atTop :=
  Iff.rfl

/-- Precomposing a sequentially weakly lower semicontinuous functional `J` with a map `F`
continuous for the weak topologies preserves sequential weak lower semicontinuity. -/
theorem weakLowerSemicontinuous.comp_continuous_mapFun {Q : Type u} {Y : Type v}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {J : Y → ℝ} (hJ : weakLowerSemicontinuous J) {F : Q → Y}
    (hF : Continuous (WeakSpace.mapFun F)) :
    weakLowerSemicontinuous (fun q : Q ↦ J (F q)) := by
  rw [weakLowerSemicontinuous_iff] at hJ ⊢
  intro f q hf
  exact hJ (hF.weakSeqTendsto_map hf)

/-- A lower semicontinuous functional on `WeakSpace ℝ H` is weakly lower semicontinuous after
pulling back along `toWeakSpace ℝ H : H ≃ₗ[ℝ] WeakSpace ℝ H`. -/
theorem LowerSemicontinuous.weakLowerSemicontinuous {J : WeakSpace ℝ H → ℝ}
    (hJ : LowerSemicontinuous J) :
    weakLowerSemicontinuous (fun f : H ↦ J (toWeakSpace ℝ H f)) := by
  intro f fStar hf
  -- Reinterpret weak sequential convergence as ordinary convergence in `WeakSpace`.
  rw [weakSeqTendsto_iff] at hf
  -- Apply the generic liminf bridge at the weak-space limit point.
  simpa using
    (LowerSemicontinuousAt.leLiminfEReal_of_tendsto
      (f := J) (x := toWeakSpace ℝ H fStar) (u := fun n ↦ toWeakSpace ℝ H (f n))
      (F := Filter.atTop) (hJ (toWeakSpace ℝ H fStar)) hf)

/-- A real-valued functional `J` on a real inner product space is sequentially weakly lower
semicontinuous if its transport to `WeakSpace ℝ H` is lower semicontinuous. -/
theorem weakLowerSemicontinuous_of_lowerSemicontinuousWeakSpace {J : H → ℝ}
    (hJ : LowerSemicontinuous
      (fun x : WeakSpace ℝ H ↦ J ((toWeakSpace ℝ H).symm x))) :
    weakLowerSemicontinuous J := by
  intro f fStar hf
  -- Apply the weak-space theorem to the pulled-back functional and simplify the equivalence.
  simpa using
    (LowerSemicontinuous.weakLowerSemicontinuous
      (H := H) (J := fun x : WeakSpace ℝ H ↦ J ((toWeakSpace ℝ H).symm x)) hJ hf)

/-- A real-valued functional on a real inner product space is sequentially weakly lower
semicontinuous if it is lower semicontinuous in the norm topology and all its sublevel sets
are convex. -/
theorem weakLowerSemicontinuous_of_convex_sublevels {J : H → ℝ}
    (hJ : LowerSemicontinuous J) (hconvex : ∀ c : ℝ, Convex ℝ (J ⁻¹' Set.Iic c)) :
    weakLowerSemicontinuous J := by
  refine weakLowerSemicontinuous_of_lowerSemicontinuousWeakSpace ?_
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  have hpreimage :
      (fun x : WeakSpace ℝ H ↦ J ((toWeakSpace ℝ H).symm x)) ⁻¹' Set.Iic c =
        (toWeakSpace ℝ H) '' (J ⁻¹' Set.Iic c) := by
    ext x
    constructor
    · intro hx
      exact ⟨(toWeakSpace ℝ H).symm x, hx, (toWeakSpace ℝ H).apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, LinearEquiv.symm_apply_apply] using hy
  rw [hpreimage]
  have hclosure :
      closure ((toWeakSpace ℝ H) '' (J ⁻¹' Set.Iic c)) =
        (toWeakSpace ℝ H) '' (J ⁻¹' Set.Iic c) := by
    rw [← (hconvex c).toWeakSpace_closure (𝕜 := ℝ), (hJ.isClosed_preimage c).closure_eq]
  rw [← hclosure]
  exact isClosed_closure

/-- The norm on a real inner product space is sequentially weakly lower semicontinuous. -/
theorem weakLowerSemicontinuous_norm :
    weakLowerSemicontinuous (fun x : H ↦ ‖x‖) := by
  refine weakLowerSemicontinuous_of_convex_sublevels continuous_norm.lowerSemicontinuous ?_
  intro c
  simpa [Set.preimage] using (convexOn_univ_norm (E := H)).convex_le c

/-- A sequence in a real Hilbert space converges in norm to `p` if and only if it
converges weakly to `p` and the extended-real limsup of its norms is at most `‖p‖`. -/
theorem InnerProductSpace.weakSeqTendsto_and_limsup_norm_le_iff_tendsto
    [CompleteSpace H] (x : ℕ → H) (p : H) :
    weakSeqTendsto x p ∧ Filter.limsup (fun n ↦ (‖x n‖ : EReal)) Filter.atTop ≤
      (‖p‖ : EReal) ↔ Filter.Tendsto x Filter.atTop (nhds p) := by
  rw [InnerProductSpace.tendsto_iff_tendsto_weakly_and_tendsto_norm x p,
    ← weakSeqTendsto_iff]
  constructor
  · rintro ⟨hx, hsup⟩
    have hinf := weakLowerSemicontinuous_iff.mp weakLowerSemicontinuous_norm hx
    exact ⟨hx, EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hinf hsup)⟩
  · rintro ⟨hx, hnorm⟩
    exact ⟨hx, (EReal.tendsto_coe.mpr hnorm).limsup_eq.le⟩

/-- For any center `d` in a real inner product space, the translated squared norm
`y ↦ ‖y - d‖ ^ 2` is sequentially weakly lower semicontinuous. -/
theorem weakLowerSemicontinuous_norm_sub_sq (d : H) :
    weakLowerSemicontinuous (fun y : H ↦ ‖y - d‖ ^ 2) := by
  have hcont : Continuous (fun y : H ↦ ‖y - d‖ ^ 2) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
  have hconvex : ∀ c : ℝ, Convex ℝ ((fun y : H ↦ ‖y - d‖ ^ 2) ⁻¹' Set.Iic c) := by
    intro c
    by_cases hc : c < 0
    · -- Negative sublevel sets are empty because squared norms are nonnegative.
      have hpreimage : (fun y : H ↦ ‖y - d‖ ^ 2) ⁻¹' Set.Iic c = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
        change ‖y - d‖ ^ 2 ≤ c at hy
        exact (not_le_of_gt hc) ((sq_nonneg ‖y - d‖).trans hy)
      rw [hpreimage]
      exact convex_empty (𝕜 := ℝ) (E := H)
    · have hc' : 0 ≤ c := le_of_not_gt hc
      have hpreimage :
          (fun y : H ↦ ‖y - d‖ ^ 2) ⁻¹' Set.Iic c = Metric.closedBall d (Real.sqrt c) := by
        ext y
        rw [Metric.mem_closedBall, dist_eq_norm]
        change ‖y - d‖ ^ 2 ≤ c ↔ ‖y - d‖ ≤ Real.sqrt c
        calc
          ‖y - d‖ ^ 2 ≤ c ↔ ‖y - d‖ ^ 2 ≤ (Real.sqrt c) ^ 2 := by rw [Real.sq_sqrt hc']
          _ ↔ ‖y - d‖ ≤ Real.sqrt c :=
            sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)
      rw [hpreimage]
      exact convex_closedBall d (Real.sqrt c)
  have hWeak : weakLowerSemicontinuous (fun y : H ↦ ‖y - d‖ ^ 2) :=
    weakLowerSemicontinuous_of_convex_sublevels (J := fun y : H ↦ ‖y - d‖ ^ 2)
      hcont.lowerSemicontinuous hconvex
  exact @hWeak

/-- If `F : Q → Y` is continuous for the weak topologies of real inner product spaces,
then for any `d : Y` the squared residual `q ↦ ‖F q - d‖ ^ 2` is sequentially weakly
lower semicontinuous. -/
theorem weakLowerSemicontinuous_residual_sq {Q : Type u} {Y : Type v}
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : Q → Y) (d : Y) (hF : Continuous (WeakSpace.mapFun F)) :
    weakLowerSemicontinuous (fun q : Q ↦ ‖F q - d‖ ^ 2) :=
  weakLowerSemicontinuous.comp_continuous_mapFun (J := fun y : Y ↦ ‖y - d‖ ^ 2)
    (F := F) (weakLowerSemicontinuous_norm_sub_sq d) hF

open scoped InnerProductSpace

/-- The distance to a fixed point in a real Hilbert space is lower semicontinuous
in the weak topology. -/
theorem WeakSpace.lowerSemicontinuous_dist [CompleteSpace H] (x : H) :
    LowerSemicontinuous (fun y : WeakSpace ℝ H ↦ dist x ((toWeakSpace ℝ H).symm y)) := by
  -- Express distance as a supremum of absolute inner products over the weak closed unit ball.
  have hrepr :
      (fun y : WeakSpace ℝ H ↦ dist x ((toWeakSpace ℝ H).symm y)) =
        fun y : WeakSpace ℝ H ↦
          ⨆ u : weakClosedUnitBall H,
            |inner ℝ ((toWeakSpace ℝ H).symm u) (x - (toWeakSpace ℝ H).symm y)| := by
    funext y
    calc
      dist x ((toWeakSpace ℝ H).symm y) = ‖x - (toWeakSpace ℝ H).symm y‖ := dist_eq_norm _ _
      _ = ‖evalOnWeakClosedUnitBall H (x - (toWeakSpace ℝ H).symm y)‖ :=
        (evalOnWeakClosedUnitBall_norm_eq _).symm
      _ = ⨆ u : weakClosedUnitBall H,
            |inner ℝ ((toWeakSpace ℝ H).symm u) (x - (toWeakSpace ℝ H).symm y)| := by
        simpa only [evalOnWeakClosedUnitBall_apply, Real.norm_eq_abs] using
          (ContinuousMap.norm_eq_iSup_norm
            (evalOnWeakClosedUnitBall H (x - (toWeakSpace ℝ H).symm y)))
  rw [hrepr]
  -- The coordinates are continuous and their values are bounded above at each point.
  refine lowerSemicontinuous_ciSup ?_ ?_
  · intro y
    refine ⟨‖x - (toWeakSpace ℝ H).symm y‖, ?_⟩
    rintro _ ⟨u, rfl⟩
    calc
      |inner ℝ ((toWeakSpace ℝ H).symm u) (x - (toWeakSpace ℝ H).symm y)|
          ≤ ‖(toWeakSpace ℝ H).symm u‖ * ‖x - (toWeakSpace ℝ H).symm y‖ :=
            abs_real_inner_le_norm _ _
      _ ≤ 1 * ‖x - (toWeakSpace ℝ H).symm y‖ :=
        mul_le_mul_of_nonneg_right (weakClosedUnitBall_norm_le_one u) (norm_nonneg _)
      _ = _ := one_mul _
  · intro u
    have hycont :
        Continuous fun y : WeakSpace ℝ H ↦
          inner ℝ ((toWeakSpace ℝ H).symm u) ((toWeakSpace ℝ H).symm y) := by
      simpa only [real_inner_comm ((toWeakSpace ℝ H).symm (u : WeakSpace ℝ H))] using
        (weakSpace_continuous_inner_right ((toWeakSpace ℝ H).symm u))
    have hcoord :
        Continuous fun y : WeakSpace ℝ H ↦
          inner ℝ ((toWeakSpace ℝ H).symm u) x -
            inner ℝ ((toWeakSpace ℝ H).symm u) ((toWeakSpace ℝ H).symm y) :=
      continuous_const.sub hycont
    simpa only [inner_sub_right] using hcoord.abs.lowerSemicontinuous
