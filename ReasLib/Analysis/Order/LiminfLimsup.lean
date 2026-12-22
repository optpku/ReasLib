/-
Source: https://github.com/TTony2019/fixed-point-iterations-in-lean
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Copyright (c) 2025 Yifan Bai, Yantao Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma, Yi Yuan, Zichen Wang, Ziyu Wang, Zaiwen Wen, Yifan Bai, Xuanzhi Ren, ReasLib, fixed-point-iterations-in-lean, lean-stat-learning-theory, Yantao Li, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Order.MonotoneConvergence
import ReasLib.Topology.Filter.NetConvergence

/-!
# Limit inferior and limit superior

Tail infima and tail suprema compute the limit inferior and limit superior
of a net in a complete lattice. For extended-real nets the tail quantities
converge to these values, and subnets attain them as limits. The corresponding
subsequence results apply to sequences. The net converges to a given point
exactly when both limiting values equal that point.

Joint continuity gives convergence of the iterated upper and lower limits
in either variable order. Adding an error tending to zero preserves both
limiting values for real sequences and preserves the extended-real limit
superior along a nontrivial filter.

## References

* Terence Tao, *Analysis II*, Chapter 2, Sections 2.2 and 2.5.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 2, Section 2.6.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 1.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 2 and 23.
-/

/-- If every value of a real sequence is nonnegative, then its limsup along
`Filter.atTop` is nonnegative. -/
public lemma limsup_nonneg_of_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    0 ≤ Filter.limsup u Filter.atTop := by
  classical
  by_cases hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u
  ·
    have hfreq : ∃ᶠ n in Filter.atTop, (0 : ℝ) ≤ u n :=
      Filter.Frequently.of_forall hu
    exact Filter.le_limsup_of_frequently_le (f := Filter.atTop) (u := u) hfreq hbounded
  ·
    have hset_empty :
        {a : ℝ | ∀ᶠ n in Filter.atTop, u n ≤ a} = ∅ := by
      ext a
      constructor
      · intro ha
        exact (hbounded ⟨a, ha⟩).elim
      · intro ha
        cases ha
    rw [Filter.limsup_eq, hset_empty, Real.sInf_empty]

open Filter

/-- If a real sequence `u` converges to `L` and lies pointwise below an eventually
lower-bounded sequence `v` whose extended-real liminf is below `⊤`, then `L` is at most
the real liminf of `v`. -/
public theorem Real.le_liminf_of_tendsto_of_le {u v : ℕ → ℝ} {L : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds L))
    (h : ∀ n, u n ≤ v n)
    (hv_bdd_below : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop v)
    (hv_liminf_ereal_ne_top : Filter.liminf (fun n => (v n : EReal)) Filter.atTop ≠ ⊤) :
    L ≤ Filter.liminf v Filter.atTop := by
  -- Use EReal for monotonicity, then convert back using the finite liminf assumption
  have h_liminf_ne_bot : Filter.liminf (fun n => (v n : EReal)) Filter.atTop ≠ ⊥ := by
    obtain ⟨M, hM⟩ := hv_bdd_below
    rw [Filter.eventually_map] at hM
    intro h_eq
    have h_le_M : (M : EReal) ≤ Filter.liminf (fun n => (v n : EReal)) Filter.atTop := by
      apply Filter.le_liminf_of_le
      · simp only [Filter.IsCoboundedUnder, Filter.IsCobounded]; use ⊤; intro a _; exact le_top
      · filter_upwards [hM] with n hn; exact EReal.coe_le_coe_iff.mpr hn
    rw [h_eq] at h_le_M; exact (EReal.bot_lt_coe M).not_ge h_le_M
  -- Now convert EReal liminf to Real liminf
  rw [Filter.liminf_eq]
  have h_bdd_above : BddAbove {a | ∀ᶠ n in Filter.atTop, a ≤ v n} := by
    use (Filter.liminf (fun n => (v n : EReal)) Filter.atTop).toReal + 1
    intro a ha; simp only [Set.mem_ofPred_eq] at ha
    have h_a_le : (a : EReal) ≤ Filter.liminf (fun n => (v n : EReal)) Filter.atTop := by
      apply Filter.le_liminf_of_le
      · simp only [Filter.IsCoboundedUnder, Filter.IsCobounded]; use ⊤; intro b _; exact le_top
      · filter_upwards [ha] with n hn; exact EReal.coe_le_coe_iff.mpr hn
    have h_toReal_eq := EReal.coe_toReal hv_liminf_ereal_ne_top h_liminf_ne_bot
    rw [← h_toReal_eq] at h_a_le
    exact le_of_lt (lt_of_le_of_lt (EReal.coe_le_coe_iff.mp h_a_le) (by linarith))
  have h_dense : ∀ ε > 0, L - ε ≤ sSup {a | ∀ᶠ n in Filter.atTop, a ≤ v n} := by
    intro ε hε
    have h_L_eps_in : L - ε ∈ {a | ∀ᶠ n in Filter.atTop, a ≤ v n} := by
      simp only [Set.mem_ofPred_eq]
      have h_ev : ∀ᶠ n in Filter.atTop, L - ε < u n :=
        hu.eventually (Ioi_mem_nhds (by linarith : L - ε < L))
      filter_upwards [h_ev] with n hn
      exact le_of_lt (lt_of_lt_of_le hn (h n))
    exact le_csSup h_bdd_above h_L_eps_in
  by_contra h_neg; push Not at h_neg
  specialize h_dense ((L - sSup {a | ∀ᶠ n in Filter.atTop, a ≤ v n}) / 2) (by linarith)
  linarith

/-- If a real sequence `x` converges to `p` and `x n ≤ y n` for every `n`,
then `p` is at most the limit inferior of `y` in the extended real line. -/
public lemma EReal.limit_le_liminf (x y : ℕ → ℝ) (p : ℝ) (h : Tendsto x atTop (nhds p))
    (hxy : ∀ n, x n ≤ y n) : Real.toEReal p ≤ liminf (fun n => Real.toEReal (y n)) atTop := by
  have hcoe : Tendsto (fun n => Real.toEReal (x n)) atTop (nhds (Real.toEReal p)) :=
    (continuous_coe_real_ereal.tendsto p).comp h
  rw [← hcoe.liminf_eq]
  exact Filter.liminf_le_liminf (Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr (hxy n))

/-- Joint continuity at a product point gives an eventual nested real epsilon band. -/
private lemma eventually_Ioo_of_continuousAt_prod
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → ℝ} {x0 : X} {y0 : Y} (hf : ContinuousAt f (x0, y0)) :
    ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ x in nhds x0, ∀ᶠ y in nhds y0,
        f (x, y) ∈ Set.Ioo (f (x0, y0) - ε) (f (x0, y0) + ε) := by
  intro ε hε
  set f0 : ℝ := f (x0, y0)
  have hdist : ∀ᶠ p in nhds (x0, y0), dist (f p) f0 < ε := by
    have h := (Metric.tendsto_nhds.1 hf.tendsto) ε hε
    simpa [f0] using h
  have hIoo :
      ∀ᶠ p in nhds (x0, y0), f p ∈ Set.Ioo (f0 - ε) (f0 + ε) := by
    refine hdist.mono ?_
    intro p hp
    have habs : |f p - f0| < ε := by
      simpa [Real.dist_eq] using hp
    have hlt : -ε < f p - f0 ∧ f p - f0 < ε := (abs_lt).1 habs
    have hleft : f0 - ε < f p := by
      linarith [hlt.1]
    have hright : f p < f0 + ε := by
      linarith [hlt.2]
    exact And.intro hleft hright
  have hprod :
      ∀ᶠ p in nhds x0 ×ˢ nhds y0, f p ∈ Set.Ioo (f0 - ε) (f0 + ε) := by
    simpa [nhds_prod_eq] using hIoo
  rcases (Filter.eventually_prod_iff).1 hprod with ⟨pa, hpa, pb, hpb, h⟩
  refine hpa.mono ?_
  intro x hx
  have hpb' : ∀ᶠ y in nhds y0, pb y := hpb
  exact hpb'.mono (fun y hy => h hx hy)

/-- At a point of joint continuity, the limsup over the second neighborhood tends to the value at that point. -/
public lemma ContinuousAt.tendsto_limsup_nhds_right
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → ℝ} {x0 : X} {y0 : Y} (hf : ContinuousAt f (x0, y0)) :
    Filter.Tendsto (fun x => Filter.limsup (fun y => f (x, y)) (nhds y0)) (nhds x0)
      (nhds (f (x0, y0))) := by
  set f0 : ℝ := f (x0, y0)
  refine (Metric.tendsto_nhds).2 ?_
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hIoo :
      ∀ᶠ x in nhds x0, ∀ᶠ y in nhds y0,
        f (x, y) ∈ Set.Ioo (f0 - ε / 2) (f0 + ε / 2) := by
    simpa [f0] using
      (eventually_Ioo_of_continuousAt_prod
        (f:=f) (x0:=x0) (y0:=y0) hf hε2)
  refine hIoo.mono ?_
  intro x hx
  have hupper_ev : ∀ᶠ y in nhds y0, f (x, y) ≤ f0 + ε / 2 := by
    refine hx.mono ?_
    intro y hy
    exact le_of_lt hy.2
  have hlower_ev : ∀ᶠ y in nhds y0, f0 - ε / 2 ≤ f (x, y) := by
    refine hx.mono ?_
    intro y hy
    exact le_of_lt hy.1
  have hco_le :
      Filter.IsCoboundedUnder (fun a b => a ≤ b) (nhds y0) (fun y => f (x, y)) :=
    Filter.isCoboundedUnder_le_of_eventually_le (l:=nhds y0)
      (f:=fun y => f (x, y)) (x:=f0 - ε / 2) hlower_ev
  have hco_ge :
      Filter.IsCoboundedUnder (fun a b => a ≥ b) (nhds y0) (fun y => f (x, y)) :=
    Filter.isCoboundedUnder_ge_of_eventually_le (l:=nhds y0)
      (f:=fun y => f (x, y)) (x:=f0 + ε / 2) hupper_ev
  have hupper :
      Filter.limsup (fun y => f (x, y)) (nhds y0) ≤ f0 + ε / 2 :=
    Filter.limsup_le_of_le (hf := hco_le) (h := hupper_ev)
  have hliminf :
      f0 - ε / 2 ≤ Filter.liminf (fun y => f (x, y)) (nhds y0) :=
    Filter.le_liminf_of_le (hf := hco_ge) (h := hlower_ev)
  have hbounded_le :
      Filter.IsBoundedUnder (fun a b => a ≤ b) (nhds y0) (fun y => f (x, y)) :=
    Filter.isBoundedUnder_of_eventually_le (f:=nhds y0)
      (u:=fun y => f (x, y)) (a:=f0 + ε / 2) hupper_ev
  have hbounded_ge :
      Filter.IsBoundedUnder (fun a b => a ≥ b) (nhds y0) (fun y => f (x, y)) :=
    Filter.isBoundedUnder_of_eventually_ge (f:=nhds y0)
      (u:=fun y => f (x, y)) (a:=f0 - ε / 2) hlower_ev
  have hlinf_le_lsup :
      Filter.liminf (fun y => f (x, y)) (nhds y0) ≤
        Filter.limsup (fun y => f (x, y)) (nhds y0) :=
    Filter.liminf_le_limsup (h:=hbounded_le) (h':=hbounded_ge)
  have hlow :
      f0 - ε / 2 ≤ Filter.limsup (fun y => f (x, y)) (nhds y0) :=
    le_trans hliminf hlinf_le_lsup
  have habs :
      |Filter.limsup (fun y => f (x, y)) (nhds y0) - f0| ≤ ε / 2 := by
    refine (abs_le).2 ?_
    constructor
    · linarith [hlow]
    · linarith [hupper]
  have hdist :
      dist (Filter.limsup (fun y => f (x, y)) (nhds y0)) f0 ≤ ε / 2 := by
    simpa [Real.dist_eq] using habs
  have hdelta : ε / 2 < ε := by linarith
  exact lt_of_le_of_lt hdist hdelta

/-- At a point of joint continuity, the liminf over the second neighborhood tends to the value at that point. -/
public lemma ContinuousAt.tendsto_liminf_nhds_right
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X × Y → ℝ} {x0 : X} {y0 : Y} (hf : ContinuousAt f (x0, y0)) :
    Filter.Tendsto (fun x => Filter.liminf (fun y => f (x, y)) (nhds y0)) (nhds x0)
      (nhds (f (x0, y0))) := by
  set f0 : ℝ := f (x0, y0)
  refine (Metric.tendsto_nhds).2 ?_
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  have hIoo :
      ∀ᶠ x in nhds x0, ∀ᶠ y in nhds y0,
        f (x, y) ∈ Set.Ioo (f0 - ε / 2) (f0 + ε / 2) := by
    simpa [f0] using
      (eventually_Ioo_of_continuousAt_prod
        (f:=f) (x0:=x0) (y0:=y0) hf hε2)
  refine hIoo.mono ?_
  intro x hx
  have hupper_ev : ∀ᶠ y in nhds y0, f (x, y) ≤ f0 + ε / 2 := by
    refine hx.mono ?_
    intro y hy
    exact le_of_lt hy.2
  have hlower_ev : ∀ᶠ y in nhds y0, f0 - ε / 2 ≤ f (x, y) := by
    refine hx.mono ?_
    intro y hy
    exact le_of_lt hy.1
  have hco_le :
      Filter.IsCoboundedUnder (fun a b => a ≤ b) (nhds y0) (fun y => f (x, y)) :=
    Filter.isCoboundedUnder_le_of_eventually_le (l:=nhds y0)
      (f:=fun y => f (x, y)) (x:=f0 - ε / 2) hlower_ev
  have hco_ge :
      Filter.IsCoboundedUnder (fun a b => a ≥ b) (nhds y0) (fun y => f (x, y)) :=
    Filter.isCoboundedUnder_ge_of_eventually_le (l:=nhds y0)
      (f:=fun y => f (x, y)) (x:=f0 + ε / 2) hupper_ev
  have hupper :
      Filter.limsup (fun y => f (x, y)) (nhds y0) ≤ f0 + ε / 2 :=
    Filter.limsup_le_of_le (hf := hco_le) (h := hupper_ev)
  have hliminf_low :
      f0 - ε / 2 ≤ Filter.liminf (fun y => f (x, y)) (nhds y0) :=
    Filter.le_liminf_of_le (hf := hco_ge) (h := hlower_ev)
  have hbounded_le :
      Filter.IsBoundedUnder (fun a b => a ≤ b) (nhds y0) (fun y => f (x, y)) :=
    Filter.isBoundedUnder_of_eventually_le (f:=nhds y0)
      (u:=fun y => f (x, y)) (a:=f0 + ε / 2) hupper_ev
  have hbounded_ge :
      Filter.IsBoundedUnder (fun a b => a ≥ b) (nhds y0) (fun y => f (x, y)) :=
    Filter.isBoundedUnder_of_eventually_ge (f:=nhds y0)
      (u:=fun y => f (x, y)) (a:=f0 - ε / 2) hlower_ev
  have hlinf_le_lsup :
      Filter.liminf (fun y => f (x, y)) (nhds y0) ≤
        Filter.limsup (fun y => f (x, y)) (nhds y0) :=
    Filter.liminf_le_limsup (h:=hbounded_le) (h':=hbounded_ge)
  have hupper_liminf :
      Filter.liminf (fun y => f (x, y)) (nhds y0) ≤ f0 + ε / 2 :=
    le_trans hlinf_le_lsup hupper
  have habs :
      |Filter.liminf (fun y => f (x, y)) (nhds y0) - f0| ≤ ε / 2 := by
    refine (abs_le).2 ?_
    constructor
    · linarith [hliminf_low]
    · linarith [hupper_liminf]
  have hdist :
      dist (Filter.liminf (fun y => f (x, y)) (nhds y0)) f0 ≤ ε / 2 := by
    simpa [Real.dist_eq] using habs
  have hdelta : ε / 2 < ε := by linarith
  exact lt_of_le_of_lt hdist hdelta

/-- The two section limits at a point of joint continuity equal the value there. -/
private lemma limUnder_sections_eq_of_continuousAt
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    limUnder (nhds y0) (fun y => f (x0, y)) = f (x0, y0) ∧
      limUnder (nhds x0) (fun x => f (x, y0)) = f (x0, y0) := by
  constructor
  ·
    have hpair : ContinuousAt (fun y : ℝ => (x0, y)) y0 :=
      ContinuousAt.prodMk continuousAt_const continuousAt_id
    have hy : ContinuousAt (fun y : ℝ => f (x0, y)) y0 := by
      simpa [Function.comp] using!
        (ContinuousAt.comp (g:=f) (f:=fun y : ℝ => (x0, y)) hf hpair)
    have hlim :
        limUnder (nhds y0) (fun y => f (x0, y)) = f (x0, y0) :=
      Filter.Tendsto.limUnder_eq hy.tendsto
    exact hlim
  ·
    have hpair : ContinuousAt (fun x : ℝ => (x, y0)) x0 :=
      ContinuousAt.prodMk continuousAt_id continuousAt_const
    have hx : ContinuousAt (fun x : ℝ => f (x, y0)) x0 := by
      simpa [Function.comp] using!
        (ContinuousAt.comp (g:=f) (f:=fun x : ℝ => (x, y0)) hf hpair)
    have hlim :
        limUnder (nhds x0) (fun x => f (x, y0)) = f (x0, y0) :=
      Filter.Tendsto.limUnder_eq hx.tendsto
    exact hlim

/-- Joint continuity at a real product point gives convergence of both orders of iterated
limsup and liminf, and equality of any two iterated neighborhood limits. -/
public theorem iterated_limsup_liminf_eq_of_continuousAt
    (f : ℝ × ℝ → ℝ) (x0 y0 : ℝ) (hf : ContinuousAt f (x0, y0)) :
    (Filter.Tendsto (fun x => Filter.limsup (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) ∧
      Filter.Tendsto (fun y => Filter.limsup (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0)))) ∧
    (Filter.Tendsto (fun x => Filter.liminf (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) ∧
      Filter.Tendsto (fun y => Filter.liminf (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0)))) ∧
    (∀ {L1 L2 : ℝ},
        Filter.Tendsto (fun x => limUnder (nhds y0) (fun y => f (x, y))) (nhds x0) (nhds L1) →
        Filter.Tendsto (fun y => limUnder (nhds x0) (fun x => f (x, y))) (nhds y0) (nhds L2) →
        L1 = L2) := by
  have hlimsup_x :
      Filter.Tendsto (fun x => Filter.limsup (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) :=
    ContinuousAt.tendsto_limsup_nhds_right (f:=f) (x0:=x0) (y0:=y0) hf
  let g : ℝ × ℝ → ℝ := fun p => f (p.2, p.1)
  have hswap : ContinuousAt (fun p : ℝ × ℝ => (p.2, p.1)) (y0, x0) :=
    continuous_swap.continuousAt
  have hg : ContinuousAt g (y0, x0) := by
    simpa [g, Function.comp] using!
      (ContinuousAt.comp (g:=f) (f:=fun p : ℝ × ℝ => (p.2, p.1)) hf hswap)
  have hlimsup_y :
      Filter.Tendsto (fun y => Filter.limsup (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0))) := by
    have h :=
      ContinuousAt.tendsto_limsup_nhds_right (f:=g) (x0:=y0) (y0:=x0) hg
    simpa [g] using h
  have hliminf_x :
      Filter.Tendsto (fun x => Filter.liminf (fun y => f (x, y)) (nhds y0)) (nhds x0)
        (nhds (f (x0, y0))) :=
    ContinuousAt.tendsto_liminf_nhds_right (f:=f) (x0:=x0) (y0:=y0) hf
  have hliminf_y :
      Filter.Tendsto (fun y => Filter.liminf (fun x => f (x, y)) (nhds x0)) (nhds y0)
        (nhds (f (x0, y0))) := by
    have h :=
      ContinuousAt.tendsto_liminf_nhds_right (f:=g) (x0:=y0) (y0:=x0) hg
    simpa [g] using h
  refine And.intro ?_ ?_
  · exact And.intro hlimsup_x hlimsup_y
  · refine And.intro ?_ ?_
    · exact And.intro hliminf_x hliminf_y
    · intro L1 L2 hL1 hL2
      have hsections :
          limUnder (nhds y0) (fun y => f (x0, y)) = f (x0, y0) ∧
            limUnder (nhds x0) (fun x => f (x, y0)) = f (x0, y0) :=
        limUnder_sections_eq_of_continuousAt (f:=f) (x0:=x0) (y0:=y0) hf
      have hL1_at := eq_of_tendsto_nhds hL1
      have hL2_at := eq_of_tendsto_nhds hL2
      have hL1_eq : L1 = f (x0, y0) := by
        have h1 : L1 = limUnder (nhds y0) (fun y => f (x0, y)) := by
          simpa using hL1_at.symm
        exact h1.trans hsections.1
      have hL2_eq : L2 = f (x0, y0) := by
        have h2 : L2 = limUnder (nhds x0) (fun x => f (x, y0)) := by
          simpa using hL2_at.symm
        exact h2.trans hsections.2
      exact hL1_eq.trans hL2_eq.symm

/-- A real sequence viewed in the extended real line tends to the top element if and only if
its limit inferior is the top element, and tends to the bottom element if and only if its limit
superior is the bottom element. -/
public theorem tendsto_ereal_top_iff_liminf_eq_top_and_tendsto_ereal_bot_iff_limsup_eq_bot
    (x : ℕ → ℝ) :
    (Filter.Tendsto (fun n => (x n : EReal)) Filter.atTop (nhds (⊤ : EReal)) ↔
        Filter.liminf (fun n => (x n : EReal)) Filter.atTop = (⊤ : EReal)) ∧
      (Filter.Tendsto (fun n => (x n : EReal)) Filter.atTop (nhds (⊥ : EReal)) ↔
        Filter.limsup (fun n => (x n : EReal)) Filter.atTop = (⊥ : EReal)) := by
  constructor
  · constructor
    · intro h
      simpa using
        (Filter.Tendsto.liminf_eq (f := Filter.atTop) (u := fun n => (x n : EReal))
          (a := (⊤ : EReal)) h)
    · intro h
      refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
      · simp [h]
      · exact le_top
  · constructor
    · intro h
      simpa using
        (Filter.Tendsto.limsup_eq (f := Filter.atTop) (u := fun n => (x n : EReal))
          (a := (⊥ : EReal)) h)
    · intro h
      refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
      · exact bot_le
      · simp [h]

namespace Net

section

variable {A : Type u} [Preorder A] [IsDirectedOrder A]

/-- The limit inferior of a net in a complete lattice is the supremum of the infima of its tails. -/
public theorem liminf_eq_sSup_tail_sInf {R : Type*} [CompleteLattice R] [Nonempty A]
    (ξ : A → R) :
    Filter.liminf ξ atTop = sSup (Set.range fun a : A ↦ sInf (ξ '' Set.Ici a)) := by
  refine le_antisymm ?_ ?_
  · calc
      Filter.liminf ξ atTop
          = sSup ((fun I ↦ sInf (ξ '' I)) '' (atTop : Filter A).sets) := by
              simpa using (Filter.liminf_eq_sSup_sInf (atTop : Filter A) ξ)
      _ ≤ sSup (Set.range fun a : A ↦ sInf (ξ '' Set.Ici a)) := by
            refine sSup_le ?_
            intro r hr
            rcases hr with ⟨I, hI, rfl⟩
            rcases mem_atTop_sets.mp hI with ⟨a, ha⟩
            exact le_trans (sInf_le_sInf (Set.image_mono ha)) (le_sSup ⟨a, rfl⟩)
  · calc
      sSup (Set.range fun a : A ↦ sInf (ξ '' Set.Ici a))
          ≤ sSup ((fun I ↦ sInf (ξ '' I)) '' (atTop : Filter A).sets) := by
            refine sSup_le ?_
            intro r hr
            rcases hr with ⟨a, rfl⟩
            exact le_sSup ⟨Set.Ici a, mem_atTop_sets.mpr ⟨a, fun _ hb ↦ hb⟩, rfl⟩
      _ = Filter.liminf ξ atTop := by
            simpa using (Filter.liminf_eq_sSup_sInf (atTop : Filter A) ξ).symm

/-- The limit superior of a net in a complete lattice is the infimum of the suprema of its tails. -/
public theorem limsup_eq_sInf_tail_sSup {R : Type*} [CompleteLattice R] [Nonempty A]
    (ξ : A → R) :
    Filter.limsup ξ atTop = sInf (Set.range fun a : A ↦ sSup (ξ '' Set.Ici a)) := by
  refine le_antisymm ?_ ?_
  · calc
      Filter.limsup ξ atTop
          = sInf ((fun I ↦ sSup (ξ '' I)) '' (atTop : Filter A).sets) := by
              simpa using (Filter.limsup_eq_sInf_sSup (atTop : Filter A) ξ)
      _ ≤ sInf (Set.range fun a : A ↦ sSup (ξ '' Set.Ici a)) := by
            refine le_sInf ?_
            intro r hr
            rcases hr with ⟨a, rfl⟩
            exact sInf_le_of_le
              ⟨Set.Ici a, mem_atTop_sets.mpr ⟨a, fun _ hb ↦ hb⟩, rfl⟩ le_rfl
  · calc
      sInf (Set.range fun a : A ↦ sSup (ξ '' Set.Ici a))
          ≤ sInf ((fun I ↦ sSup (ξ '' I)) '' (atTop : Filter A).sets) := by
            refine le_sInf ?_
            intro r hr
            rcases hr with ⟨I, hI, rfl⟩
            rcases mem_atTop_sets.mp hI with ⟨a, ha⟩
            exact sInf_le_of_le ⟨a, rfl⟩ (sSup_le_sSup (Set.image_mono ha))
      _ = Filter.limsup ξ atTop := by
            simpa using (Filter.limsup_eq_sInf_sSup (atTop : Filter A) ξ).symm

/-- The tail formulas for the limit inferior and limit superior of a net in a complete lattice. -/
public theorem tail_liminf_limsup_formulas {R : Type*} [CompleteLattice R] [Nonempty A]
    (ξ : A → R) :
    Filter.liminf ξ atTop = sSup (Set.range fun a : A ↦ sInf (ξ '' Set.Ici a)) ∧
      Filter.limsup ξ atTop = sInf (Set.range fun a : A ↦ sSup (ξ '' Set.Ici a)) := by
  exact ⟨liminf_eq_sSup_tail_sInf ξ, limsup_eq_sInf_tail_sSup ξ⟩

end

variable {A : Type u} [Nonempty A] [Preorder A] [IsDirectedOrder A]

/-- The net of infima over inclusive tails of an extended-real-valued net converges to its
limit inferior. -/
public theorem tendsto_tailInf_liminf (ξ : A → EReal) :
    Tendsto (fun a ↦ sInf (ξ '' Set.Ici a)) atTop (nhds (Filter.liminf ξ atTop)) := by
  have hmono : Monotone (fun a ↦ sInf (ξ '' Set.Ici a)) := by
    intro a b hab
    exact sInf_le_sInf (Set.image_mono (Set.Ici_subset_Ici.mpr hab))
  rw [liminf_eq_sSup_tail_sInf ξ]
  exact tendsto_atTop_iSup hmono

/-- The net of suprema over inclusive tails of an extended-real-valued net converges to its
limit superior. -/
public theorem tendsto_tailSup_limsup (ξ : A → EReal) :
    Tendsto (fun a ↦ sSup (ξ '' Set.Ici a)) atTop (nhds (Filter.limsup ξ atTop)) := by
  have hanti : Antitone (fun a ↦ sSup (ξ '' Set.Ici a)) := by
    intro a b hab
    exact sSup_le_sSup (Set.image_mono (Set.Ici_subset_Ici.mpr hab))
  rw [limsup_eq_sInf_tail_sSup ξ]
  exact tendsto_atTop_iInf hanti

/-- An extended-real-valued net has a subnet converging to its limit inferior, given by
a monotone cofinal reindexing map. -/
public theorem exists_subnet_tendsto_liminf (ξ : A → EReal) :
    ∃ (B : Type u) (_ : Nonempty B) (_ : Preorder B) (_ : IsDirectedOrder B) (φ : B → A)
      (_ : Monotone φ) (_ : Tendsto φ atTop atTop),
        Tendsto (ξ ∘ φ) atTop (nhds (Filter.liminf ξ atTop)) := by
  rcases mapClusterPt_atTop_iff_exists_subnet_tendsto.mp
    (MapClusterPt.liminf (u := ξ) (f := atTop)) with
    ⟨B, hB, hPreorder, hDirected, φ, hMonotone, hTendsto, hConv⟩
  exact ⟨B, hB, hPreorder, hDirected, φ, hMonotone, hTendsto, hConv⟩

/-- An extended-real-valued net has a subnet converging to its limit superior, given by
a monotone cofinal reindexing map. -/
public theorem exists_subnet_tendsto_limsup (ξ : A → EReal) :
    ∃ (B : Type u) (_ : Nonempty B) (_ : Preorder B) (_ : IsDirectedOrder B) (φ : B → A)
      (_ : Monotone φ) (_ : Tendsto φ atTop atTop),
        Tendsto (ξ ∘ φ) atTop (nhds (Filter.limsup ξ atTop)) := by
  rcases mapClusterPt_atTop_iff_exists_subnet_tendsto.mp
    (MapClusterPt.limsup (u := ξ) (f := atTop)) with
    ⟨B, hB, hPreorder, hDirected, φ, hMonotone, hTendsto, hConv⟩
  exact ⟨B, hB, hPreorder, hDirected, φ, hMonotone, hTendsto, hConv⟩

/-- An extended-real-valued net converges to `x` exactly when its limit inferior and limit
superior both equal `x`. -/
public theorem tendsto_iff_liminf_eq_limsup_eq {x : EReal} (ξ : A → EReal) :
    Tendsto ξ atTop (nhds x) ↔
      Filter.liminf ξ atTop = x ∧ Filter.limsup ξ atTop = x := by
  constructor
  · intro hξ
    exact ⟨hξ.liminf_eq, hξ.limsup_eq⟩
  · rintro ⟨h_liminf, h_limsup⟩
    exact tendsto_of_liminf_eq_limsup h_liminf h_limsup

/-- An extended-real-valued sequence has a strictly increasing subsequence reindexing
along which it converges to its limit inferior. -/
public theorem exists_subsequence_tendsto_liminf (ξ : ℕ → EReal) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ξ ∘ φ) atTop (nhds (Filter.liminf ξ atTop)) := by
  exact (MapClusterPt.liminf (u := ξ) (f := atTop)).tendsto_subseq

/-- An extended-real-valued sequence has a strictly increasing subsequence reindexing
along which it converges to its limit superior. -/
public theorem exists_subsequence_tendsto_limsup (ξ : ℕ → EReal) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (ξ ∘ φ) atTop (nhds (Filter.limsup ξ atTop)) := by
  exact (MapClusterPt.limsup (u := ξ) (f := atTop)).tendsto_subseq

end Net

/-- Adding a real-valued error term that tends to `0` does not change
the real `liminf` or `limsup` along `atTop`, even under mathlib's convention for unbounded
real-valued filters. -/
public theorem Real.liminf_limsup_add_zero (u e : ℕ → ℝ)
    (he : Tendsto e atTop (nhds 0)) :
    liminf (fun n ↦ u n + e n) atTop = liminf u atTop ∧
      limsup (fun n ↦ u n + e n) atTop = limsup u atTop := by
  have he_bdd_ge : IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop e := he.isBoundedUnder_ge
  have he_bdd_le : IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop e := he.isBoundedUnder_le
  have hneg_bdd_ge : IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop (fun n ↦ -e n) := by
    simpa using he.neg.isBoundedUnder_ge
  have hneg_bdd_le : IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop (fun n ↦ -e n) := by
    simpa using he.neg.isBoundedUnder_le
  have he_liminf : liminf e atTop = 0 := he.liminf_eq
  have he_limsup : limsup e atTop = 0 := he.limsup_eq
  have hcancel : (fun n ↦ -e n + (u n + e n)) = u := by
    funext n
    ring
  have liminf_empty (w : ℕ → ℝ) (h : ¬ IsBoundedUnder (· ≥ ·) atTop w) :
      liminf w atTop = 0 := by
    have hempty : {a : ℝ | ∀ᶠ n in atTop, a ≤ w n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun a ha ↦ h ⟨a, ha⟩
    rw [Filter.liminf_eq, hempty, Real.sSup_empty]
  have limsup_empty (w : ℕ → ℝ) (h : ¬ IsBoundedUnder (· ≤ ·) atTop w) :
      limsup w atTop = 0 := by
    have hempty : {a : ℝ | ∀ᶠ n in atTop, w n ≤ a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun a ha ↦ h ⟨a, ha⟩
    rw [Filter.limsup_eq, hempty, Real.sInf_empty]
  have liminf_unbounded (w : ℕ → ℝ) (h : ¬ IsCoboundedUnder (· ≥ ·) atTop w) :
      liminf w atTop = 0 := by
    rw [Filter.liminf_eq]
    exact Real.sSup_of_not_bddAbove (fun ⟨a, ha⟩ ↦ h ⟨a, ha⟩)
  have limsup_unbounded (w : ℕ → ℝ) (h : ¬ IsCoboundedUnder (· ≤ ·) atTop w) :
      limsup w atTop = 0 := by
    rw [Filter.limsup_eq]
    exact Real.sInf_of_not_bddBelow (fun ⟨a, ha⟩ ↦ h ⟨a, ha⟩)
  constructor
  · by_cases hu_cob : IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop u
    · by_cases hu_bdd : IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop u
      · -- In the bounded/cobounded regime, the additive liminf inequalities apply directly.
        apply le_antisymm
        · calc
            liminf (fun n ↦ u n + e n) atTop = liminf (e + u) atTop := by
              apply Filter.liminf_congr
              exact Filter.Eventually.of_forall fun n ↦ by simp [Pi.add_apply, add_comm]
            _ ≤ limsup e atTop + liminf u atTop := by
              exact liminf_add_le he_bdd_ge he_bdd_le hu_bdd hu_cob
            _ = liminf u atTop := by simp [he_limsup]
        · calc
            liminf u atTop = liminf e atTop + liminf u atTop := by simp [he_liminf]
            _ ≤ liminf (e + u) atTop := by
              exact le_liminf_add he_bdd_ge he_bdd_le hu_bdd hu_cob
            _ = liminf (fun n ↦ u n + e n) atTop := by
              apply Filter.liminf_congr
              exact Filter.Eventually.of_forall fun n ↦ by simp [Pi.add_apply, add_comm]
      · -- If `u` has no eventual lower bound, the same remains true after adding a bounded error.
        have hsum : ¬ IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop (fun n ↦ u n + e n) := by
          intro h
          have h' :
              IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop
                (fun n ↦ -e n + (u n + e n)) :=
            Filter.isBoundedUnder_ge_add hneg_bdd_ge h
          have h'' : IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop u := by
            exact hcancel ▸ h'
          exact hu_bdd h''
        simp [liminf_empty _ hu_bdd, liminf_empty _ hsum]
    · -- Adding a bounded perturbation preserves failure of coboundedness from below.
      have hsum : ¬ IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop (fun n ↦ u n + e n) := by
        intro h
        have h' :
            IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop
              (fun n ↦ -e n + (u n + e n)) :=
          Filter.isCoboundedUnder_ge_add hneg_bdd_le h
        have h'' : IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≥ x2) atTop u := by
          exact hcancel ▸ h'
        exact hu_cob h''
      simp [liminf_unbounded _ hu_cob, liminf_unbounded _ hsum]
  · by_cases hu_cob : IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop u
    · by_cases hu_bdd : IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop u
      · -- The bounded/cobounded `limsup` case is the dual argument.
        apply le_antisymm
        · calc
            limsup (fun n ↦ u n + e n) atTop = limsup (e + u) atTop := by
              apply Filter.limsup_congr
              exact Filter.Eventually.of_forall fun n ↦ by simp [Pi.add_apply, add_comm]
            _ ≤ limsup e atTop + limsup u atTop := by
              exact limsup_add_le he_bdd_ge he_bdd_le hu_cob hu_bdd
            _ = limsup u atTop := by simp [he_limsup]
        · calc
            limsup u atTop = limsup u atTop + liminf e atTop := by simp [he_liminf]
            _ ≤ limsup (u + e) atTop := by
              exact le_limsup_add hu_bdd hu_cob he_bdd_le he_bdd_ge
            _ = limsup (fun n ↦ u n + e n) atTop := rfl
      · -- The additive perturbation cannot restore eventual upper boundedness.
        have hsum : ¬ IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop (fun n ↦ u n + e n) := by
          intro h
          have h' :
              IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop
                (fun n ↦ -e n + (u n + e n)) :=
            Filter.isBoundedUnder_le_add hneg_bdd_le h
          have h'' : IsBoundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop u := by
            exact hcancel ▸ h'
          exact hu_bdd h''
        simp [limsup_empty _ hu_bdd, limsup_empty _ hsum]
    · -- The additive perturbation also preserves failure of coboundedness from above.
      have hsum : ¬ IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop (fun n ↦ u n + e n) := by
        intro h
        have h' :
            IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop
              (fun n ↦ -e n + (u n + e n)) :=
          Filter.isCoboundedUnder_le_add hneg_bdd_ge h
        have h'' : IsCoboundedUnder (fun x1 x2 : ℝ ↦ x1 ≤ x2) atTop u := by
          exact hcancel ▸ h'
        exact hu_cob h''
      simp [limsup_unbounded _ hu_cob, limsup_unbounded _ hsum]

/-- If two real sequences differ by a term tending to `0`, then their
`liminf` and `limsup` agree along `atTop`. -/
public theorem Real.liminf_limsup_eq_of_sub (u v : ℕ → ℝ)
    (h : Tendsto (fun n ↦ u n - v n) atTop (nhds 0)) :
    liminf u atTop = liminf v atTop ∧ limsup u atTop = limsup v atTop := by
  have h_add := Real.liminf_limsup_add_zero v (fun n ↦ u n - v n) h
  constructor
  · -- Rewrite `u` as `v + (u - v)` and invoke the additive stability lemma.
    calc
      liminf u atTop = liminf (fun n ↦ v n + (u n - v n)) atTop := by
        apply Filter.liminf_congr
        exact Filter.Eventually.of_forall fun n ↦ by ring
      _ = liminf v atTop := h_add.1
  · -- The same rewriting yields the `limsup` identity.
    calc
      limsup u atTop = limsup (fun n ↦ v n + (u n - v n)) atTop := by
        apply Filter.limsup_congr
        exact Filter.Eventually.of_forall fun n ↦ by ring
      _ = limsup v atTop := h_add.2

/-- Adding an extended-real function that tends to zero along a nontrivial filter leaves
the limsup unchanged. -/
public lemma ENNReal.limsup_add_tendsto_zero_right {α : Type*} {F : Filter α} [F.NeBot]
    (f g : α → EReal) (hg : Tendsto g F (nhds (0 : EReal))) :
    limsup (fun x ↦ f x + g x) F = limsup f F := by
  change limsup (f + g) F = limsup f F
  have hlimsup_g : limsup g F = 0 := hg.limsup_eq
  have hliminf_g : liminf g F = 0 := hg.liminf_eq
  apply le_antisymm
  · -- The upper bound comes from the limsup of the perturbation.
    simpa only [hlimsup_g, add_zero] using
      (EReal.limsup_add_le (u := f) (v := g) (f := F)
        (Or.inr (by rw [hlimsup_g]; simp)) (Or.inr (by rw [hlimsup_g]; simp)))
  · -- The lower bound uses the liminf of the perturbation.
    simpa only [hliminf_g, add_zero] using (EReal.le_limsup_add (u := f) (v := g) (f := F))
