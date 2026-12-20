/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.KurdykaLojasiewicz.Semialgebraic
import ReasLib.Analysis.KurdykaLojasiewicz.Power
import ReasLib.Analysis.KurdykaLojasiewicz.LocalConvergence
import ReasLib.RingTheory.MvPolynomial.Semialgebraic.PowerBounds
import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Projection
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Power desingularizers for semialgebraic objectives

A pointwise Kurdyka–Łojasiewicz witness for a Euclidean objective with
semialgebraic finite graph can be replaced by a scaled power with
exponent in `(0, 1]`. The proof takes the infimum of the norms of local
Fréchet subgradients on each positive value level, adjoining one to
keep each fiber nonempty. The resulting scalar profile is semialgebraic.
Its power lower bound passes to limiting subgradients and determines the
new desingularizer.
-/

public section

open Filter Set
open scoped Topology

namespace KurdykaLojasiewicz

/-- The graph of the infimum of nonempty, bounded-below
semialgebraic scalar fibers is semialgebraic. -/
private lemma isSemialgebraic_infimum_graph {S : ℝ → Set ℝ}
    (hS : {z : Unit ⊕ Unit → ℝ | z (Sum.inr ()) ∈ S (z (Sum.inl ()))}.isSemialgebraic)
    (hNE : ∀ t, (S t).Nonempty) (hBelow : ∀ t, BddBelow (S t)) :
    (scalarGraphOn (fun t ↦ sInf (S t)) univ).isSemialgebraic := by
  let K := (Unit ⊕ Unit) ⊕ Unit
  let a : MvPolynomial K ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  let v : MvPolynomial K ℝ := MvPolynomial.X (Sum.inr ())
  have hA : {z : K → ℝ | z (Sum.inr ()) ∈ S (z (Sum.inl (Sum.inl ())))}.isSemialgebraic := by
    simpa only [v, MvPolynomial.eval_X, Function.comp_apply] using
      @Set.isSemialgebraicScalarPullback Unit K _ _ (fun t s ↦ s ∈ S (t ())) hS
        (fun _ ↦ Sum.inl (Sum.inl ())) v
  have hLe : {z : K → ℝ | z (Sum.inl (Sum.inr ())) ≤ z (Sum.inr ())}.isSemialgebraic := by
    simpa only [a, v, MvPolynomial.eval_X] using Set.isSemialgebraicEval_le a v
  have hLt : {z : K → ℝ | z (Sum.inr ()) < z (Sum.inl (Sum.inr ()))}.isSemialgebraic := by
    simpa only [a, v, MvPolynomial.eval_X] using Set.isSemialgebraicEval_lt v a
  -- The infimum is a lower bound, and every strictly larger real fails to be one.
  have hl := @Set.isSemialgebraicForallScalar (Unit ⊕ Unit) _
    (fun z s ↦ s ∈ S (z (Sum.inl ())) → z (Sum.inr ()) ≤ s)
    (Set.isSemialgebraic_binary hA hLe (· → ·))
  have hE := @Set.isSemialgebraicExistsScalar (Unit ⊕ Unit) _
    (fun z s ↦ s ∈ S (z (Sum.inl ())) ∧ s < z (Sum.inr ()))
    (Set.isSemialgebraic_binary hA hLt And)
  let L := (Unit ⊕ Unit) ⊕ Unit
  let bound : MvPolynomial L ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  let u : MvPolynomial L ℝ := MvPolynomial.X (Sum.inr ())
  have hEPulled :
      {z : L → ℝ | ∃ s ∈ S (z (Sum.inl (Sum.inl ()))), s < z (Sum.inr ())}.isSemialgebraic := by
    simpa only [u, MvPolynomial.eval_X, Function.comp_apply] using
      @Set.isSemialgebraicScalarPullback Unit L _ _ (fun t y ↦ ∃ s ∈ S (t ()), s < y) hE
        (fun _ ↦ Sum.inl (Sum.inl ())) u
  have hAbove : {z : L → ℝ | z (Sum.inl (Sum.inr ())) < z (Sum.inr ())}.isSemialgebraic := by
    simpa only [bound, u, MvPolynomial.eval_X] using Set.isSemialgebraicEval_lt bound u
  have hGreatest := @Set.isSemialgebraicForallScalar (Unit ⊕ Unit) _
    (fun z y ↦ z (Sum.inr ()) < y → ∃ s ∈ S (z (Sum.inl ())), s < y)
    (Set.isSemialgebraic_binary hAbove hEPulled (· → ·))
  convert Set.isSemialgebraic_binary hl hGreatest And using 1
  ext z
  simp only [scalarGraphOn, mem_ofPred_eq, mem_univ, true_and]
  constructor
  · intro hz
    rw [hz]
    exact ⟨fun _ hs ↦ csInf_le (hBelow _) hs, fun _ hy ↦ exists_lt_of_csInf_lt (hNE _) hy⟩
  · rintro ⟨hlow, hclose⟩
    refine le_antisymm (le_csInf (hNE _) hlow) (le_of_not_gt fun h ↦ ?_)
    obtain ⟨s, hs, hlt⟩ := hclose _ h
    exact (csInf_le (hBelow _) hs).not_gt hlt

/-- On a window where a semialgebraic scalar function is
positive, dividing the input coordinate by that function preserves semialgebraicity. -/
private lemma isSemialgebraic_div_graph {l : ℝ → ℝ} {η : ℝ}
    (hGraph : (scalarGraphOn l univ).isSemialgebraic) (hPos : ∀ t ∈ Ioo 0 η, 0 < l t) :
    (scalarGraphOn (fun t ↦ t / l t) (Ioo 0 η)).isSemialgebraic := by
  let K := (Unit ⊕ Unit) ⊕ Unit
  let x : MvPolynomial K ℝ := MvPolynomial.X (Sum.inl (Sum.inl ()))
  let y : MvPolynomial K ℝ := MvPolynomial.X (Sum.inl (Sum.inr ()))
  let s : MvPolynomial K ℝ := MvPolynomial.X (Sum.inr ())
  -- Project the auxiliary denominator coordinate subject to its graph and the product equation.
  have hL : {z : K → ℝ | z (Sum.inr ()) = l (z (Sum.inl (Sum.inl ())))}.isSemialgebraic := by
    have hg : {z : Unit ⊕ Unit → ℝ | z (Sum.inr ()) = l (z (Sum.inl ()))}.isSemialgebraic := by
      simpa only [scalarGraphOn, mem_univ, true_and] using hGraph
    simpa only [s, MvPolynomial.eval_X, Function.comp_apply] using
      @Set.isSemialgebraicScalarPullback Unit K _ _ (fun t v ↦ v = l (t ()))
        hg (fun _ ↦ Sum.inl (Sum.inl ())) s
  have hEq : {z : K → ℝ | z (Sum.inl (Sum.inr ())) * z (Sum.inr ()) =
      z (Sum.inl (Sum.inl ()))}.isSemialgebraic := by
    simpa only [x, y, s, map_mul, MvPolynomial.eval_X] using
      Set.isSemialgebraicEval_eq (y * s) x
  have hw : {z : K → ℝ | z (Sum.inl (Sum.inl ())) ∈ Ioo 0 η}.isSemialgebraic := by
    simpa only [x, map_zero, MvPolynomial.eval_X, MvPolynomial.eval_C, mem_Ioo, mem_ofPred_eq] using
      Set.isSemialgebraic_binary (Set.isSemialgebraicEval_lt 0 x)
        (Set.isSemialgebraicEval_lt x (MvPolynomial.C η)) And
  have hProj := @Set.isSemialgebraicExistsScalar (Unit ⊕ Unit) _ (fun z v ↦
    (v = l (z (Sum.inl ())) ∧ z (Sum.inr ()) * v = z (Sum.inl ())) ∧ z (Sum.inl ()) ∈ Ioo 0 η)
    (Set.isSemialgebraic_binary (Set.isSemialgebraic_binary hL hEq And) hw And)
  convert hProj using 1
  ext z
  simp only [scalarGraphOn, mem_ofPred_eq]
  constructor
  · rintro ⟨ht, hy⟩
    exact ⟨_, ⟨rfl, (eq_div_iff (hPos _ ht).ne').mp hy⟩, ht⟩
  · rintro ⟨_, ⟨rfl, hmul⟩, ht⟩
    exact ⟨ht, (eq_div_iff (hPos _ ht).ne').mpr hmul⟩

/-- The clipped fibers of Fréchet norms on a ball,
parameterized by a finite energy gap, form a semialgebraic relation. -/
private lemma isSemialgebraic_clipped_level_norm {d : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ}
    (hσ : Function.isSemialgebraic (σ ∘ WithLp.toLp 2))
    (x : EuclideanSpace ℝ (Fin d)) (a R : ℝ) (hR : 0 < R) :
    {z : Unit ⊕ Unit → ℝ | z (Sum.inr ()) ∈ insert (1 : ℝ)
      {s | ∃ y ∈ Metric.ball x R, ∃ v ∈ Subdifferential.frechet (WithBot.some ∘ σ) y,
        σ y = ((a + z (Sum.inl ())) : WithTop ℝ) ∧ s = ‖v‖}}.isSemialgebraic := by
  let D := Fin d
  let coord : Unit ⊕ (D ⊕ (D ⊕ Unit)) → (Unit ⊕ Unit) ⊕ (D ⊕ D) :=
    Sum.elim (Sum.inl ∘ Sum.inl)
      (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim (Sum.inr ∘ Sum.inr) (Sum.inl ∘ Sum.inr)))
  -- Relabel the norm as an output coordinate and project away the two vectors.
  have hPull := Set.isSemialgebraic_preimage_polynomial (Set.isSemialgebraicLevelNorm hσ x a R hR)
    (MvPolynomial.X ∘ coord)
  have hProj := Set.isSemialgebraic_exists_block hPull
  have hOne := Set.isSemialgebraicEval_eq (MvPolynomial.X (Sum.inr () : Unit ⊕ Unit))
    (MvPolynomial.C (1 : ℝ))
  convert Set.isSemialgebraic_binary hOne hProj Or using 1
  ext z
  simp only [mem_ofPred_eq, mem_preimage, Function.comp_apply, MvPolynomial.eval_X,
    MvPolynomial.eval_C, coord, Sum.elim_inl, Sum.elim_inr, mem_insert_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨y, hy, v, hv, hval, hn⟩
    exact ⟨Sum.elim (WithLp.ofLp y) (WithLp.ofLp v), hy, hv, hval, hn⟩
  · rintro ⟨w, hy, hv, hval, hn⟩
    exact ⟨WithLp.toLp 2 (w ∘ Sum.inl), hy, WithLp.toLp 2 (w ∘ Sum.inr), hv, hval, hn⟩

/-- A pointwise KL witness for a finite-graph semialgebraic Euclidean objective can be
replaced by a scaled power with exponent in `(0, 1]`. -/
theorem AtWith.exists_power_of_semialgebraic {d : ℕ}
    {σ : EuclideanSpace ℝ (Fin d) → WithTop ℝ} {x : EuclideanSpace ℝ (Fin d)} {φ : ℝ → ℝ}
    (hσ : Function.isSemialgebraic (σ ∘ WithLp.toLp 2)) (hAt : AtWith (WithBot.some ∘ σ) x φ) :
    ∃ c θ : ℝ, 0 < c ∧ θ ∈ Ico 0 1 ∧ AtWith (WithBot.some ∘ σ) x (fun t ↦ c * t ^ (1 - θ)) := by
  let F : EuclideanSpace ℝ (Fin d) → EReal := WithBot.some ∘ σ
  let a := (F x).toReal
  obtain ⟨η, U, hη, hU, hφ, hKL⟩ := hAt.exists_neighborhood
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp hU
  have hη₀ : ((0 : ℝ) : EReal) < η := EReal.coe_zero.symm ▸ hη
  have hηN : {t : ℝ | (t : EReal) < η} ∈ 𝓝 0 :=
    continuous_coe_real_ereal.continuousAt.preimage_mem_nhds (Iio_mem_nhds hη₀)
  obtain ⟨δ, hδ, hδBall⟩ := Metric.mem_nhds_iff.mp hηN
  have hWindow {t : ℝ} (ht : t ∈ Ico 0 δ) : (t : EReal) < η := by
    apply hδBall
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] using ht.2
  let S (t : ℝ) : Set ℝ := insert 1 {s | ∃ y ∈ Metric.ball x R,
    ∃ v ∈ Subdifferential.frechet F y, σ y = ((a + t) : WithTop ℝ) ∧ s = ‖v‖}
  let l t := sInf (S t)
  have hNE t : (S t).Nonempty := Set.insert_nonempty _ _
  have hBelow t : BddBelow (S t) := by
    refine ⟨0, fun s hs ↦ ?_⟩
    rcases mem_insert_iff.mp hs with rfl | ⟨y, hy, v, hv, hval, rfl⟩
    · exact zero_le_one
    · exact norm_nonneg _
  have hGraph := isSemialgebraic_infimum_graph
    (isSemialgebraic_clipped_level_norm hσ x a R hR) hNE hBelow
  -- The original KL inequality lower-bounds every Fréchet norm on the level.
  have hLower {t : ℝ} (ht : t ∈ Ioo 0 δ) : min 1 (1 / deriv φ t) ≤ l t := by
    have hDeriv := hφ.deriv_pos ht.1 (hWindow ⟨ht.1.le, ht.2⟩)
    refine le_csInf (hNE t) fun s hs ↦ ?_
    rcases mem_insert_iff.mp hs with rfl | ⟨y, hy, v, hv, hval, rfl⟩
    · exact min_le_left _ _
    have hValue : F y = ((a + t : ℝ) : EReal) := congrArg WithBot.some hval
    have hGap : (F y).toReal - (F x).toReal = t := by
      rw [hValue, EReal.toReal_coe, add_sub_cancel_left]
    have hybot : F y ≠ ⊥ := hValue.symm ▸ EReal.coe_ne_bot _
    have hytop : F y < ⊤ := hValue.symm ▸ EReal.coe_lt_top _
    have hReal := hKL y (hBall hy) hybot hytop
    rw [hGap] at hReal
    have hv' : v ∈ Subdifferential.limiting F y := Subdifferential.mem_limiting_iff.mpr
      ⟨fun _ ↦ y, fun _ ↦ v, fun _ ↦ hv, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
    have hNorm := KurdykaLojasiewicz.one_le_mul_of_kl_of_mem hv' le_rfl hDeriv.le
      (hReal ht.1 (hWindow ⟨ht.1.le, ht.2⟩))
    exact (min_le_right _ _).trans ((div_le_iff₀ hDeriv).mpr (hNorm.trans_eq (mul_comm _ _)))
  have hPos {t : ℝ} (ht : t ∈ Ioo 0 δ) : 0 < l t :=
    (lt_min zero_lt_one (one_div_pos.mpr (hφ.deriv_pos ht.1 (hWindow ⟨ht.1.le, ht.2⟩)))).trans_le
      (hLower ht)
  let w t := t / l t
  have hW {t : ℝ} (ht : t ∈ Ioo 0 δ) : 0 ≤ w t := (div_pos ht.1 (hPos ht)).le
  have hWGraph : (scalarGraphOn w (Ioo 0 δ)).isSemialgebraic :=
    isSemialgebraic_div_graph hGraph (fun _ ↦ hPos)
  have ⟨hZero, _, hCont, hConc, hSmooth, _⟩ := hφ
  have hZeroMem : (0 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} := ⟨le_rfl, hη₀⟩
  have hLimφ : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hmem : {s : ℝ | 0 ≤ s ∧ (s : EReal) < η} ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsGT hδ) fun _ ht ↦ ⟨ht.1.le, hWindow ⟨ht.1.le, ht.2⟩⟩
    have h := (hCont 0 hZeroMem).mono_of_mem_nhdsWithin hmem
    simpa only [ContinuousWithinAt, hZero] using h
  have hRight : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  have hId : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hLim : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    -- Concavity bounds `t * deriv φ t` by `φ t`, so the quotient tends to zero.
    have hMax : Tendsto (fun t ↦ max t (φ t)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [max_self] using hId.max hLimφ
    refine squeeze_zero' (hRight.mono fun _ ht ↦ hW ht) ?_ hMax
    filter_upwards [hRight] with t ht
    have hD := hφ.deriv_pos ht.1 (hWindow ⟨ht.1.le, ht.2⟩)
    have hDiff := (hSmooth.contDiffAt
      (inter_mem (Ioi_mem_nhds ht.1) (continuous_coe_real_ereal.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (hWindow ⟨ht.1.le, ht.2⟩))))).differentiableAt_one
    have hSlope := hConc.deriv_le_slope hZeroMem ⟨ht.1.le, hWindow ⟨ht.1.le, ht.2⟩⟩ ht.1 hDiff
    rw [slope_def_field, hZero, sub_zero, sub_zero, le_div_iff₀ ht.1] at hSlope
    apply (div_le_iff₀ (hPos ht)).mpr
    rcases le_total (1 : ℝ) (1 / deriv φ t) with hle | hle
    · have h := hLower ht
      rw [min_eq_left hle] at h
      exact (le_max_left _ _).trans (le_mul_of_one_le_right (ht.1.le.trans (le_max_left _ _)) h)
    · have h := hLower ht
      rw [min_eq_right hle, div_le_iff₀ hD] at h
      have hφle : t ≤ max t (φ t) * l t := by
        apply le_of_mul_le_mul_right _ hD
        calc
          t * deriv φ t ≤ φ t := (mul_comm _ _).le.trans hSlope
          _ ≤ max t (φ t) := le_max_right _ _
          _ ≤ (max t (φ t) * l t) * deriv φ t := by
            rw [mul_assoc]
            exact le_mul_of_one_le_right (ht.1.le.trans (le_max_left _ _)) h
      exact hφle
  obtain ⟨A, ε, e, hA, hε, he, hPower⟩ := Set.exists_power_upper_bound_of_semialgebraic_graph
    hδ hWGraph (fun _ ↦ hW) hLim
  -- Transfer the resulting power lower bound from Fréchet to limiting subgradients.
  have hC : 0 < A / ε := div_pos hA hε.1
  have hWitness : AtWith F x (fun t ↦ (A / ε) * t ^ ε) := by
    refine KurdykaLojasiewicz.atWithOfFrechetBound hAt.1 hAt.2.1 he.1 Metric.isOpen_ball
      (Metric.mem_ball_self hR) (isDesingularizingOn_scaled_rpow hC hε.1 hε.2) ?_
    intro y hy ht v hv
    let t := (F y).toReal - a
    have htδ : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans_le he.2⟩
    obtain ⟨hybot, hytop, _⟩ := Subdifferential.mem_frechet_iff.mp hv
    have hVal : σ y = ((a + t : ℝ) : WithTop ℝ) := WithBot.coe_inj.mp
      ((EReal.coe_toReal hytop.ne hybot).symm.trans (congrArg ((↑) : ℝ → EReal)
        (add_sub_cancel _ _).symm))
    have hLe : l t ≤ ‖v‖ := csInf_le (hBelow _) (mem_insert_of_mem 1 ⟨y, hy, v, hv, hVal, rfl⟩)
    have hSL := (div_le_iff₀ (hPos htδ)).mp (hPower t ht)
    have hS : t ≤ A * t ^ ε * ‖v‖ :=
      hSL.trans (mul_le_mul_of_nonneg_left hLe (mul_nonneg hA.le (Real.rpow_nonneg ht.1.le _)))
    have hT : 0 < t := ht.1
    have hD := ((@Real.hasDerivAt_rpow_const t ε (Or.inl hT.ne')).const_mul (A / ε)).deriv
    have hDeriv : (A / ε) * (ε * t ^ (ε - 1)) = A * t ^ ε / t := by
      rw [Real.rpow_sub_one hT.ne']
      field_simp [hε.1.ne', hT.ne']
    rw [hD, hDeriv, div_mul_eq_mul_div, le_div_iff₀ hT, one_mul]
    exact hS
  have hExp : 1 - (1 - ε) = ε := by ring
  exact ⟨A / ε, 1 - ε, hC, ⟨sub_nonneg.mpr hε.2, sub_lt_self 1 hε.1⟩,
    hExp.symm ▸ hWitness⟩

end KurdykaLojasiewicz
