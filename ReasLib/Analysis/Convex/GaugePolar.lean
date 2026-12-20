/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ReasLib.Analysis.Convex.Gauge
public import ReasLib.Analysis.Convex.PolarSet
public import ReasLib.Analysis.Convex.ClosedWithTopFunction.Supremum
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.SeparationQuotient.Section
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Minkowski functionals as suprema over polar sets

On a finite-dimensional real seminormed inner-product space, the Minkowski
functional of a closed convex set containing zero is the supremum of the inner
products against its polar set at each point where the functional is finite.
The active polar vectors are exactly those whose inner products equal the
Minkowski functional at that point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization*, Chapter 3.
-/

public section

open scoped Pointwise Set MinkowskiFunctional WithTopConvexAnalysis

universe u

namespace MinkowskiFunctional

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (Q : Set E)

/-- At a finite extended-gauge value, the Minkowski functional is the coerced real value of the
extended gauge. -/
private lemma eq_coe_toReal_of_egauge_ne_top
    {x : E} (hx : egauge NNReal Q x ≠ ⊤) :
    ψ[Q] x = (((egauge NNReal Q x).toReal : ℝ) : WithTop ℝ) := by
  change
    (if egauge NNReal Q x = ⊤ then ⊤ else (((egauge NNReal Q x).toReal : ℝ) : WithTop ℝ)) =
      (((egauge NNReal Q x).toReal : ℝ) : WithTop ℝ)
  simp [hx]

/-- At a point `y` of the effective domain of the Minkowski functional of `Q`, the pairing of
a polar vector `g` with `y` is bounded above by the Minkowski value. -/
theorem inner_le_of_mem_polarSet
    {g y : E} (hg : g ∈ Qᵒ⊙) (hy : y ∈ dom (ψ[Q])) :
    (inner ℝ g y : WithTop ℝ) ≤ ψ[Q] y := by
  -- Rewrite the Minkowski value through the canonical real-valued gauge.
  rw [minkowskiFunctional_eq_gauge hy]
  -- Rewrite the polar condition as the pointwise pairing bound on `Q`.
  rw [Set.mem_polarSet_iff_forall_inner_left_le_one] at hg
  have hreal : inner ℝ g y ≤ gauge Q y := by
    -- Approximate the infimum defining the gauge by an actual scaling witness.
    let e : ENNReal := egauge NNReal Q y
    have he_ne_top : e ≠ ⊤ := by
      intro he_top
      have hpsi_lt_top : ψ[Q] y < ⊤ := by
        simpa [mem_withTopEffectiveDomain_iff] using hy
      have hpsi_top : ψ[Q] y = ⊤ := by
        change
          (if egauge NNReal Q y = ⊤ then ⊤ else (((egauge NNReal Q y).toReal : ℝ) : WithTop ℝ)) =
            ⊤
        simp [e, he_top]
      simp [hpsi_top] at hpsi_lt_top
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let r : NNReal := ⟨e.toReal + ε, add_nonneg ENNReal.toReal_nonneg hε.le⟩
    have htoReal_lt : e.toReal < (r : ℝ) := by
      change e.toReal < e.toReal + ε
      linarith
    have hr_ne_top : (r : ENNReal) ≠ ⊤ := by
      simp
    have he_lt : e < (r : ENNReal) := by
      apply (ENNReal.toReal_lt_toReal he_ne_top hr_ne_top).1
      rw [ENNReal.coe_toReal]
      exact htoReal_lt
    rcases (egauge_lt_iff.1 he_lt) with ⟨c, hyc, hc_lt⟩
    rcases hyc with ⟨z, hz, hyz⟩
    have hz_pair : inner ℝ g z ≤ 1 := hg z hz
    have hinner_le_c : inner ℝ g ((c : NNReal) • z) ≤ c := by
      calc
        inner ℝ g ((c : NNReal) • z) = (c : ℝ) * inner ℝ g z := by
          simpa [NNReal.smul_def, mul_comm] using (real_inner_smul_right g z (c : ℝ))
        _ ≤ (c : ℝ) * 1 := by gcongr
        _ = c := by simp
    have he_toReal_eq_gauge : e.toReal = gauge Q y := by
      have hy_eq_toReal :
          ψ[Q] y = ((e.toReal : ℝ) : WithTop ℝ) := by
        simpa [e] using eq_coe_toReal_of_egauge_ne_top Q he_ne_top
      have hy_eq_gauge :
          ψ[Q] y = ((gauge Q y : ℝ) : WithTop ℝ) := by
        rw [minkowskiFunctional_eq_gauge hy]
      have hcoe : ((e.toReal : ℝ) : WithTop ℝ) = ((gauge Q y : ℝ) : WithTop ℝ) := by
        exact hy_eq_toReal.symm.trans hy_eq_gauge
      exact WithTop.coe_injective hcoe
    have hy_lt : inner ℝ g y < e.toReal + ε := by
      calc
        inner ℝ g y = inner ℝ g ((c : NNReal) • z) := by
          simp [hyz]
        _ < e.toReal + ε := by
          have hc_lt_real : (c : ℝ) < (r : ℝ) :=
            NNReal.coe_lt_coe.mpr (by simpa using hc_lt)
          exact hinner_le_c.trans_lt hc_lt_real
    simpa [he_toReal_eq_gauge] using hy_lt
  change (((inner ℝ g y : ℝ) : WithTop ℝ)) ≤ ((gauge Q y : ℝ) : WithTop ℝ)
  exact_mod_cast hreal

/-- For a closed convex set `Q` containing zero in a finite-dimensional real seminormed
inner-product space, every positive level below the real gauge at `x` is exceeded by the
pairing of a polar vector with `x`. -/
private lemma exists_polarVector_gt_of_lt_gauge
    [FiniteDimensional ℝ E]
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (h0Q : (0 : E) ∈ Q)
    {x : E} {c : ℝ}
    (hc_pos : 0 < c)
    (hc_lt : c < gauge Q x) :
    ∃ g ∈ Qᵒ⊙, c < inner ℝ g x := by
  -- We separate `x` from `c • Q`, then rewrite the separator through `InnerProductSpace.toDual`.
  let s : Set E := c • Q
  have hs_convex : Convex ℝ s := by
    simpa [s] using hQ_convex.smul c
  have hs_closed : IsClosed s := by
    simpa [s] using hQ_closed.smul_of_ne_zero (c := c) hc_pos.ne'
  have hzero_mem : (0 : E) ∈ s := by
    change (0 : E) ∈ c • Q
    refine ⟨0, h0Q, ?_⟩
    simp
  have hx_not_mem : x ∉ s := by
    intro hx_mem
    have hx_le : gauge Q x ≤ c := by
      simpa [s] using gauge_le_of_mem hc_pos.le hx_mem
    linarith
  -- Strictly separate the point from the closed convex scaled set.
  obtain ⟨f, u, hsep, hfx⟩ :=
    geometric_hahn_banach_closed_point hs_convex hs_closed hx_not_mem
  let fbar : StrongDual ℝ (SeparationQuotient E) :=
    SeparationQuotient.liftCLM f fun x y hxy ↦ (hxy.map f.continuous).eq
  let vbar : SeparationQuotient E := (InnerProductSpace.toDual ℝ (SeparationQuotient E)).symm fbar
  let v : E := SeparationQuotient.outCLM ℝ E vbar
  have hmk_v : SeparationQuotient.mk v = vbar := by
    simp [v]
  have happly : ∀ z : E, f z = inner ℝ v z := by
    intro z
    have hrepr :
        fbar (SeparationQuotient.mk z) =
          inner ℝ vbar (SeparationQuotient.mk z) := by
      exact (InnerProductSpace.toDual_symm_apply (x := SeparationQuotient.mk z)).symm
    have hleft : fbar (SeparationQuotient.mk z) = f z := by
      simp [fbar]
    have hright : inner ℝ vbar (SeparationQuotient.mk z) = inner ℝ v z := by
      rw [← hmk_v]
      simp
    exact hleft.symm.trans (hrepr.trans hright)
  have hu_pos : 0 < u := by
    have hzero_lt : f 0 < u := hsep 0 hzero_mem
    simpa using hzero_lt
  let g : E := (c / u) • v
  have hg_polar : g ∈ Qᵒ⊙ := by
    rw [Set.mem_polarSet_iff_forall_inner_left_le_one]
    intro y hy
    have hcy_mem : c • y ∈ s := by
      change c • y ∈ c • Q
      exact Set.smul_mem_smul_set hy
    have hcy_lt : f (c • y) < u := hsep (c • y) hcy_mem
    have hvy_lt_u : c * inner ℝ v y < u := by
      simpa [happly (c • y), real_inner_smul_right, mul_comm] using hcy_lt
    have hratio_lt : (c / u) * inner ℝ v y < 1 := by
      have hratio_lt' : (c * inner ℝ v y) / u < 1 := by
        exact (div_lt_one hu_pos).2 hvy_lt_u
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hratio_lt'
    exact le_of_lt <| by
      simpa [g, real_inner_smul_left] using hratio_lt
  have hvx_gt : u < inner ℝ v x := by
    simpa [happly x] using hfx
  have hcg : c < inner ℝ g x := by
    have hcu_pos : 0 < c / u := div_pos hc_pos hu_pos
    have hmul_lt : (c / u) * u < (c / u) * inner ℝ v x :=
      mul_lt_mul_of_pos_left hvx_gt hcu_pos
    have hc_eq : c = (c / u) * u := by
      field_simp [hu_pos.ne']
    calc
      c = (c / u) * u := hc_eq
      _ < (c / u) * inner ℝ v x := hmul_lt
      _ = inner ℝ g x := by
        simp [g, real_inner_smul_left]
  exact ⟨g, hg_polar, hcg⟩

/-- For a closed convex set `Q` containing zero in a finite-dimensional real seminormed
inner-product space, the supremum of the polar pairings at a finite point equals the
Minkowski functional of `Q` there. -/
theorem pointwiseSupremumOn_polarSet_eq
    [FiniteDimensional ℝ E]
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (h0Q : (0 : E) ∈ Q)
    {x : E} (hx : x ∈ dom (ψ[Q])) :
    pointwiseSupremumOn (Qᵒ⊙) (fun y g : E ↦ (inner ℝ g y : WithTop ℝ)) x = ψ[Q] x := by
  let φ : E → E → WithTop ℝ := fun y g ↦ (inner ℝ g y : WithTop ℝ)
  change pointwiseSupremumOn (Qᵒ⊙) φ x = ψ[Q] x
  have hzero_polar : (0 : E) ∈ Qᵒ⊙ := by
    rw [Set.mem_polarSet_iff_forall_inner_left_le_one]
    intro z hz
    simp
  have hupper :
      pointwiseSupremumOn (Qᵒ⊙) φ x ≤ ((gauge Q x : ℝ) : WithTop ℝ) := by
    -- Bound each polar slice by the canonical gauge value and take the supremum.
    exact ClosedConvexOn.pointwiseSupremumOn_le_of_forall_le
      (Δ := Qᵒ⊙) (φ := φ) (x := x) (t := gauge Q x)
      ⟨0, hzero_polar⟩ fun g hg ↦ by
        simpa [φ, minkowskiFunctional_eq_gauge hx] using
          inner_le_of_mem_polarSet (Q := Q) hg hx
  have hsup_dom : x ∈ dom (pointwiseSupremumOn (Qᵒ⊙) φ) := by
    rw [mem_withTopEffectiveDomain_iff]
    exact lt_of_le_of_lt hupper (by simp)
  have hlower_real : gauge Q x ≤ withTopRealPart (pointwiseSupremumOn (Qᵒ⊙) φ) x := by
    -- If the supremum were smaller than the gauge, a midpoint level would be exceeded by some
    -- polar slice, contradicting the definition of the supremum.
    by_contra hlt
    have hsup_lt : withTopRealPart (pointwiseSupremumOn (Qᵒ⊙) φ) x < gauge Q x :=
      lt_of_not_ge hlt
    have hsup_nonneg : 0 ≤ withTopRealPart (pointwiseSupremumOn (Qᵒ⊙) φ) x := by
      exact (le_withTopRealPart_iff hsup_dom).2 (by simpa [φ] using
        (ClosedConvexOn.slice_le_pointwiseSupremumOn (Δ := Qᵒ⊙) (φ := φ) (x := x)
          (y := (0 : E)) hzero_polar))
    let c : ℝ := (withTopRealPart (pointwiseSupremumOn (Qᵒ⊙) φ) x + gauge Q x) / 2
    have hc_def :
        c = (withTopRealPart (pointwiseSupremumOn (Qᵒ⊙) φ) x + gauge Q x) / 2 := rfl
    have hc_pos : 0 < c := by
      rw [hc_def]
      linarith
    have hc_lt : c < gauge Q x := by
      rw [hc_def]
      linarith
    have hsup_lt_c : withTopRealPart (pointwiseSupremumOn (Qᵒ⊙) φ) x < c := by
      rw [hc_def]
      linarith
    obtain ⟨g, hg_polar, hcg⟩ :=
      exists_polarVector_gt_of_lt_gauge (Q := Q) hQ_closed hQ_convex h0Q hc_pos hc_lt
    have hslice_le :
        (inner ℝ g x : WithTop ℝ) ≤ pointwiseSupremumOn (Qᵒ⊙) φ x :=
      ClosedConvexOn.slice_le_pointwiseSupremumOn (Δ := Qᵒ⊙) (φ := φ) (x := x) hg_polar
    have hslice_real_le : inner ℝ g x ≤
        withTopRealPart (pointwiseSupremumOn (Qᵒ⊙) φ) x := by
      exact (le_withTopRealPart_iff hsup_dom).2 hslice_le
    exact (not_lt_of_ge (le_trans hcg.le hslice_real_le)) hsup_lt_c
  -- Convert the real lower bound back to the `WithTop` equality.
  apply le_antisymm
  · simpa [minkowskiFunctional_eq_gauge hx] using hupper
  · rw [minkowskiFunctional_eq_gauge hx]
    rw [← coe_withTopRealPart hsup_dom]
    exact_mod_cast hlower_real

/-- For a closed convex set `Q` containing zero in a finite-dimensional real seminormed
inner-product space, the active indices of the polar-pairing supremum at a finite point
are the polar vectors whose pairings equal the Minkowski value. -/
theorem activePolarIndices_eq_touching
    {x : E} [FiniteDimensional ℝ E]
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (h0Q : (0 : E) ∈ Q)
    (hx : x ∈ dom (ψ[Q])) :
    pointwiseSupremumOnActiveIndices (Qᵒ⊙) (fun y g : E ↦ (inner ℝ g y : WithTop ℝ)) x =
      Qᵒ⊙ ∩ {g | (inner ℝ g x : WithTop ℝ) = ψ[Q] x} := by
  ext g
  rw [mem_pointwiseSupremumOnActiveIndices_iff,
    pointwiseSupremumOn_polarSet_eq Q hQ_closed hQ_convex h0Q hx]
  rfl

end MinkowskiFunctional
