/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EpigraphHull
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.Compactness
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Convex envelopes from compact graphs

Extend a continuous real-valued function on a nonempty compact subset of a finite-dimensional
coordinate space by positive infinity outside that subset. Its convex hull function is closed
and proper. Its epigraph is the sum of the convex hull of the restricted graph and the upward
vertical ray.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 17.
-/

public section

open scoped Pointwise

namespace ReasLib.Analysis.Convex

/-- If `f` has a real lower bound on the nonempty set `S`, the convex hull function
of its extension by positive infinity is proper convex. -/
lemma properConvexFunctionOn_hull_add_indicator {n : Nat} {S : Set (Fin n → Real)}
    (hS_ne : S.Nonempty) {f : (Fin n → Real) → Real} {m : Real}
    (hm : ∀ x ∈ S, m ≤ f x) :
    (let fExt : (Fin n → Real) → EReal := fun x => (f x : EReal) + extendedIndicator S x
    ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt)) := by
  classical
  intro fExt
  have hconv :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt) := by
    simpa using (convexHullFunction_greatest_convex_minorant (g := fExt)).1
  have hle :
      convexHullFunction fExt ≤ fExt :=
    (convexHullFunction_greatest_convex_minorant (g := fExt)).2.1
  rcases hS_ne with ⟨x0, hx0S⟩
  have hmem : (x0, f x0) ∈ epigraph (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt) := by
    refine (mem_epigraph_univ_iff (f := convexHullFunction fExt)).2 ?_
    have hle' := hle x0
    simpa [fExt, extendedIndicator, hx0S] using hle'
  have hne_epi :
      Set.Nonempty (epigraph (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt)) :=
    ⟨(x0, f x0), hmem⟩
  have hconst_conv :
      ConvexFunctionOn (Set.univ : Set (Fin n → Real)) (fun _ => (m : EReal)) :=
    (properConvexFunctionOn_const (n := n) m).1
  have hconst_le : (fun _ => (m : EReal)) ≤ fExt := by
    intro x
    by_cases hx : x ∈ S
    ·
      have hmx : (m : EReal) ≤ (f x : EReal) :=
        (EReal.coe_le_coe_iff).2 (hm x hx)
      simpa [fExt, extendedIndicator, hx] using hmx
    ·
      simp [fExt, extendedIndicator_of_not_mem hx]
  have hconst_le_fconv :
      (fun _ => (m : EReal)) ≤ convexHullFunction fExt :=
    (convexHullFunction_greatest_convex_minorant (g := fExt)).2.2
      (fun _ => (m : EReal)) hconst_conv hconst_le
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin n → Real)), convexHullFunction fExt x ≠ (⊥ : EReal) := by
    intro x _ hxbot
    have hle' := hconst_le_fconv x
    have hEq : (m : EReal) = (⊥ : EReal) := by
      have hle'' := hle'
      simp [hxbot] at hle''
    exact (EReal.coe_ne_bot m) hEq
  exact ⟨hconv, hne_epi, by simpa using hnotbot⟩

/-- The graph of `f` over a compact set is compact. -/
private lemma isCompact_graph_on {n : Nat} {S : Set (Fin n → Real)}
    (hS : IsCompact S) {f : (Fin n → Real) → Real} (hf : ContinuousOn f S) :
    IsCompact ((fun x => (x, f x)) '' S) := by
  have hcont : ContinuousOn (fun x : Fin n → Real => (x, f x)) S := by
    simpa using (continuousOn_id.prodMk hf)
  exact hS.image_of_continuousOn hcont

/-- The convex hull of the graph of a continuous function on a closed bounded
subset of ℝⁿ is compact. -/
private theorem isCompact_convexHull_graph {n : Nat} {S : Set (Fin n → ℝ)}
    (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S)
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f S) :
    IsCompact (convexHull ℝ ((fun x => (x, f x)) '' S)) :=
  isCompact_convexHull_of_isCompact
    (isCompact_graph_on (Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd) hf)

/-- The Minkowski sum of the vertical ray and the convex hull of the graph is closed. -/
private lemma isClosed_verticalRay_add_convexHull_graph {n : Nat} {S : Set (Fin n → Real)}
    (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S) {f : (Fin n → Real) → Real}
    (hf : ContinuousOn f S) :
    (let F : Set ((Fin n → Real) × Real) := (fun x => (x, f x)) '' S
    let K : Set ((Fin n → Real) × Real) := {p | p.1 = 0 ∧ 0 ≤ p.2}
    IsClosed (K + convexHull ℝ F)) := by
  classical
  intro F K
  have hK_closed : IsClosed K := by
    have hK1 : IsClosed {p : (Fin n → Real) × Real | p.1 = 0} :=
      isClosed_eq continuous_fst continuous_const
    have hK2 : IsClosed {p : (Fin n → Real) × Real | 0 ≤ p.2} :=
      isClosed_le continuous_const continuous_snd
    have hK : K =
        {p : (Fin n → Real) × Real | p.1 = 0} ∩ {p : (Fin n → Real) × Real | 0 ≤ p.2} := by
      ext p
      constructor
      · intro hp
        exact ⟨hp.1, hp.2⟩
      · intro hp
        exact ⟨hp.1, hp.2⟩
    simpa [hK] using hK1.inter hK2
  have hF_compact : IsCompact (convexHull ℝ F) := by
    simpa using
      (isCompact_convexHull_graph (S := S) hS_closed hS_bdd (f := f) hf)
  exact IsClosed.add_right_of_isCompact hK_closed hF_compact

/-- Over a closed bounded set on which `f` is continuous, the real-height epigraph of
the convex hull function of the extension by positive infinity is the sum of the
nonnegative vertical ray and the convex hull of the graph of `f` on the set. -/
lemma epigraph_convexHullFunction_eq_ray_add_convexHull_graph {n : Nat} {S : Set (Fin n → Real)}
    (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S) {f : (Fin n → Real) → Real}
    (hf : ContinuousOn f S) :
    (let fExt : (Fin n → Real) → EReal := fun x => (f x : EReal) + extendedIndicator S x
    let F : Set ((Fin n → Real) × Real) := (fun x => (x, f x)) '' S
    let K : Set ((Fin n → Real) × Real) := {p | p.1 = 0 ∧ 0 ≤ p.2}
    epigraph (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt) =
      K + convexHull ℝ F) := by
  classical
  intro fExt F K
  let C : Set ((Fin n → Real) × Real) := K + convexHull ℝ F
  have hEpi_fExt : epigraph (Set.univ : Set (Fin n → Real)) fExt = K + F := by
    ext p
    rcases p with ⟨x, μ⟩
    constructor
    · intro hp
      have hle : fExt x ≤ (μ : EReal) :=
        (mem_epigraph_univ_iff (f := fExt)).1 hp
      have hx : x ∈ S := by
        by_contra hx
        have htop : (⊤ : EReal) ≤ (μ : EReal) := by
          have hle_top := hle
          simp [fExt, extendedIndicator_of_not_mem hx] at hle_top
        have hEq : (μ : EReal) = ⊤ := (top_le_iff).1 htop
        exact (EReal.coe_ne_top _ hEq).elim
      have hle' : (f x : EReal) ≤ (μ : EReal) := by
        simpa [fExt, extendedIndicator, hx] using hle
      have hle'' : f x ≤ μ := (EReal.coe_le_coe_iff).1 hle'
      have hk : (0, μ - f x) ∈ K := by
        refine ⟨by simp, ?_⟩
        linarith
      have hq : (x, f x) ∈ F := ⟨x, hx, rfl⟩
      have hsum : (0, μ - f x) + (x, f x) = (x, μ) := by
        ext <;> simp [sub_eq_add_neg, add_comm, add_left_comm]
      exact (Set.mem_add).2 ⟨(0, μ - f x), hk, (x, f x), hq, hsum⟩
    · intro hp
      rcases (Set.mem_add).1 hp with ⟨k, hk, q, hq, hsum⟩
      rcases hq with ⟨x', hx', rfl⟩
      have hsum0 := congrArg Prod.fst hsum
      have hx_eq : x' = x := by
        simpa [hk.1, add_comm, add_left_comm, add_assoc] using hsum0
      have hx : x ∈ S := by
        simpa [hx_eq] using hx'
      have hle' : (f x : EReal) ≤ ((f x + k.2 : Real) : EReal) := by
        have hle'' : f x ≤ f x + k.2 := by
          exact le_add_of_nonneg_right hk.2
        exact (EReal.coe_le_coe_iff).2 hle''
      have hmem : fExt x ≤ ((f x + k.2 : Real) : EReal) := by
        simpa [fExt, extendedIndicator, hx] using hle'
      have hle : fExt x ≤ (μ : EReal) := by
        have hsum1 := congrArg Prod.snd hsum
        have hsum3 : k.2 + f x = μ := by
          simpa [hx_eq] using hsum1
        simpa [hsum3, add_comm, add_left_comm, add_assoc] using hmem
      exact (mem_epigraph_univ_iff (f := fExt)).2 hle
  have hK_conv : Convex Real K := by
    intro p hp q hq a b ha hb hsum
    rcases hp with ⟨hp1, hp2⟩
    rcases hq with ⟨hq1, hq2⟩
    refine ⟨?_, ?_⟩
    ·
      have : (a • p + b • q).1 = 0 := by
        simp [hp1, hq1]
      simpa using this
    ·
      have hp2' : 0 ≤ a * p.2 := mul_nonneg ha hp2
      have hq2' : 0 ≤ b * q.2 := mul_nonneg hb hq2
      have : 0 ≤ a * p.2 + b * q.2 := add_nonneg hp2' hq2'
      simpa [smul_eq_mul, add_comm, add_left_comm, add_assoc] using this
  have hconvHull_epi :
      convexHull ℝ (epigraph (Set.univ : Set (Fin n → Real)) fExt) = C := by
    have hconv_add :
        convexHull ℝ (K + F) = convexHull ℝ K + convexHull ℝ F := by
      simpa using (convexHull_add (R := Real) (s := K) (t := F))
    simpa [hEpi_fExt, C, hK_conv.convexHull_eq] using hconv_add
  have hconvFun_eq :
      convexHullFunction fExt =
        fun x =>
          sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ C }) := by
    funext x
    simp [convexHullFunction_eq_inf_section, hconvHull_epi, C]
  ext p
  rcases p with ⟨x, μ⟩
  constructor
  · intro hp
    have hle : convexHullFunction fExt x ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff (f := convexHullFunction fExt)).1 hp
    have hle' :
        sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ C }) ≤ (μ : EReal) := by
      simpa [hconvFun_eq] using hle
    let Fx : Set ((Fin n → Real) × Real) := convexHull ℝ F ∩ {q | q.1 = x}
    have hFx_nonempty : Fx.Nonempty := by
      by_contra hFx
      have hSx_empty :
          { μ : ℝ | (x, μ) ∈ C } = ∅ := by
        ext μ'
        constructor
        · intro hμ'
          rcases (Set.mem_add).1 hμ' with ⟨k, hk, q, hq, hsum⟩
          have hq1 : q.1 = x := by
            have hsum0 := congrArg Prod.fst hsum
            simpa [hk.1] using hsum0
          have hFx' : q ∈ Fx := ⟨hq, hq1⟩
          exact (hFx ⟨q, hFx'⟩).elim
        · intro hμ'
          cases hμ'
      have htop : (⊤ : EReal) ≤ (μ : EReal) := by
        have hle_top := hle'
        simp [hSx_empty] at hle_top
      have hEq : (μ : EReal) = ⊤ := (top_le_iff).1 htop
      exact (EReal.coe_ne_top _ hEq).elim
    have hFx_compact : IsCompact Fx := by
      have hF_compact : IsCompact (convexHull ℝ F) := by
        simpa using
          (isCompact_convexHull_graph (S := S) hS_closed hS_bdd (f := f) hf)
      have hclosed :
          IsClosed {q : (Fin n → Real) × Real | q.1 = x} :=
        isClosed_eq continuous_fst continuous_const
      simpa [Fx] using hF_compact.inter_right hclosed
    have hcont_snd : ContinuousOn (fun q : (Fin n → Real) × Real => q.2) Fx := by
      simpa using (continuous_snd.continuousOn : ContinuousOn (fun q => q.2) Fx)
    rcases hFx_compact.exists_isMinOn hFx_nonempty hcont_snd with
      ⟨q0, hq0Fx, hq0min⟩
    rcases hq0Fx with ⟨hq0F, hq0x⟩
    have hq0x' : q0.1 = x := by
      simpa using hq0x
    have hq0eq : q0 = (x, q0.2) := by
      ext <;> simp [hq0x']
    have hq0C : (x, q0.2) ∈ C := by
      have hK0 : (0, (0 : Real)) ∈ K := by
        simp [K]
      have hmem := Set.add_mem_add (s := K) (t := convexHull ℝ F) hK0 hq0F
      have hmem' : (0, (0 : Real)) + q0 ∈ C := by
        simpa [C] using hmem
      have hsum : (0, (0 : Real)) + q0 = (x, q0.2) := by
        rw [hq0eq]
        ext <;> simp
      exact hsum ▸ hmem'
    have hq0min' : ∀ q ∈ Fx, q0.2 ≤ q.2 := by
      have hq0min' :
          ∀ᶠ q in Filter.principal Fx, q0.2 ≤ q.2 := by
        simpa [IsMinOn, IsMinFilter] using hq0min
      simpa [Filter.eventually_principal] using hq0min'
    have hq0lb :
        ∀ μ' ∈ { μ : ℝ | (x, μ) ∈ C }, q0.2 ≤ μ' := by
      intro μ' hμ'
      rcases (Set.mem_add).1 hμ' with ⟨k, hk, q, hq, hsum⟩
      have hq1 : q.1 = x := by
        have hsum0 := congrArg Prod.fst hsum
        simpa [hk.1] using hsum0
      have hqFx : q ∈ Fx := ⟨hq, hq1⟩
      have hq0le : q0.2 ≤ q.2 := hq0min' q hqFx
      have hqle : q.2 ≤ μ' := by
        have hsum1 := congrArg Prod.snd hsum
        have hsum2 : q.2 + k.2 = μ' := by
          simpa [add_comm, add_left_comm, add_assoc] using hsum1
        linarith [hk.2, hsum2]
      exact le_trans hq0le hqle
    have hSx_eq :
        sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ C }) =
          (q0.2 : EReal) := by
      have hle_sInf :
          sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ C }) ≤ (q0.2 : EReal) :=
        sInf_le ⟨q0.2, hq0C, rfl⟩
      have hge_sInf :
          (q0.2 : EReal) ≤
            sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ C }) := by
        refine le_sInf ?_
        intro z hz
        rcases hz with ⟨μ', hμ', rfl⟩
        exact (EReal.coe_le_coe_iff).2 (hq0lb μ' hμ')
      exact le_antisymm hle_sInf hge_sInf
    have hq0leμ : q0.2 ≤ μ := by
      have hle'' : (q0.2 : EReal) ≤ (μ : EReal) := by
        simpa [hSx_eq] using hle'
      exact (EReal.coe_le_coe_iff).1 hle''
    have hk : (0, μ - q0.2) ∈ K := by
      refine ⟨by simp, ?_⟩
      linarith
    have hsum : (0, μ - q0.2) + q0 = (x, μ) := by
      ext <;> simp [hq0x', sub_eq_add_neg, add_comm, add_left_comm]
    exact (Set.mem_add).2 ⟨(0, μ - q0.2), hk, q0, hq0F, hsum⟩
  · intro hp
    have hle' :
        sInf ((fun μ : ℝ => (μ : EReal)) '' { μ : ℝ | (x, μ) ∈ C }) ≤ (μ : EReal) :=
      sInf_le ⟨μ, hp, rfl⟩
    have hle : convexHullFunction fExt x ≤ (μ : EReal) := by
      simpa [hconvFun_eq] using hle'
    exact (mem_epigraph_univ_iff (f := convexHullFunction fExt)).2 hle

/-- Closedness of the epigraph of the convex hull function for `fExt`. -/
private lemma isClosed_epigraph_hull_add_indicator {n : Nat} {S : Set (Fin n → Real)}
    (hS_closed : IsClosed S) (hS_bdd : Bornology.IsBounded S) {f : (Fin n → Real) → Real}
    (hf : ContinuousOn f S) :
    (let fExt : (Fin n → Real) → EReal := fun x => (f x : EReal) + extendedIndicator S x
    IsClosed (epigraph (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt))) := by
  classical
  intro fExt
  let F : Set ((Fin n → Real) × Real) := (fun x => (x, f x)) '' S
  let K : Set ((Fin n → Real) × Real) := {p | p.1 = 0 ∧ 0 ≤ p.2}
  have hclosed :
      IsClosed (K + convexHull ℝ F) := by
    simpa [F, K] using
      (isClosed_verticalRay_add_convexHull_graph (S := S) hS_closed hS_bdd (f := f) hf)
  have hEq :
      epigraph (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt) =
        K + convexHull ℝ F := by
    simpa [fExt, F, K] using
      (epigraph_convexHullFunction_eq_ray_add_convexHull_graph (S := S) hS_closed hS_bdd (f := f) hf)
  simpa [hEq] using hclosed

/-- For a continuous real-valued function on a nonempty closed bounded subset of ℝⁿ,
the convex hull function of its extension by positive infinity is closed and proper. -/
theorem closed_proper_convexHullFunction_add_indicator
    {n : Nat} {S : Set (Fin n → Real)} (hS_ne : S.Nonempty) (hS_closed : IsClosed S)
    (hS_bdd : Bornology.IsBounded S) {f : (Fin n → Real) → Real} (hf : ContinuousOn f S) :
    (let fExt : (Fin n → Real) → EReal := fun x => (f x : EReal) + extendedIndicator S x
    ERealFunction.ClosedConvexFunction (n := n) (convexHullFunction fExt) ∧
      ProperConvexFunctionOn (S := (Set.univ : Set (Fin n → Real))) (convexHullFunction fExt)) := by
  classical
  let fExt : (Fin n → Real) → EReal := fun x => (f x : EReal) + extendedIndicator S x
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨m, hm⟩ := hS_compact.bddBelow_image hf
  have hm_on : ∀ x ∈ S, m ≤ f x := fun x hx => hm ⟨x, hx, rfl⟩
  have hproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt) := by
    simpa [fExt] using
      (properConvexFunctionOn_hull_add_indicator (S := S) hS_ne (f := f) hm_on)
  have hclosed_epi :
      IsClosed (epigraph (Set.univ : Set (Fin n → Real)) (convexHullFunction fExt)) := by
    simpa [fExt] using
      (isClosed_epigraph_hull_add_indicator (S := S) hS_closed hS_bdd (f := f) hf)
  have hclosed_sub :
      ∀ α : Real, IsClosed {x | convexHullFunction fExt x ≤ (α : EReal)} :=
    (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph
      (f := convexHullFunction fExt)).2.mpr hclosed_epi
  have hls : LowerSemicontinuous (convexHullFunction fExt) :=
    (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph
      (f := convexHullFunction fExt)).1.mpr hclosed_sub
  have hclosed :
      ERealFunction.ClosedConvexFunction (convexHullFunction fExt) :=
    (properConvexFunction_closed_iff_lowerSemicontinuous
      (f := convexHullFunction fExt) hproper).2 hls
  exact ⟨hclosed, hproper⟩

end ReasLib.Analysis.Convex
