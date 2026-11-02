module

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Real.Archimedean
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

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
      · simpa [h]
      · exact le_top
  · constructor
    · intro h
      simpa using
        (Filter.Tendsto.limsup_eq (f := Filter.atTop) (u := fun n => (x n : EReal))
          (a := (⊥ : EReal)) h)
    · intro h
      refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
      · exact bot_le
      · simpa [h]
