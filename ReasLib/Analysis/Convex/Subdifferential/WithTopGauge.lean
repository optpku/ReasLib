/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.GaugePolar
public import ReasLib.Analysis.Convex.Subdifferential.WithTop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Subdifferential of the Minkowski functional

At a finite point of the Minkowski functional, its vector subdifferential consists
of the vectors in the polar set whose pairing with the point equals the functional
value. For a closed convex set containing the origin in finite dimension, this
gives the whole polar set at the origin and the active polar indices in the
supremum representation at each finite point.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*
  (2004), Chapter 3.
-/

public section

open scoped Pointwise Set MinkowskiFunctional WithTopConvexAnalysis

universe u

namespace WithTopConvexAnalysis

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (Q : Set E)

/-- If the extended gauge of `Q` is finite at `x`, then the Minkowski functional is finite at `x`. -/
private lemma minkowskiFunctional_lt_top_of_egauge_ne_top
    {x : E} (hx : egauge NNReal Q x ≠ ⊤) :
    ψ[Q] x < ⊤ := by
  change
    (if egauge NNReal Q x = ⊤ then ⊤ else (((egauge NNReal Q x).toReal : ℝ) : WithTop ℝ)) < ⊤
  simp [hx]

/-- The Minkowski functional of `Q` is at most one on `Q`. -/
private lemma minkowskiFunctional_le_one_of_mem
    {z : E} (hz : z ∈ Q) :
    ψ[Q] z ≤ (1 : WithTop ℝ) := by
  -- First show that `z` is a finite point of the Minkowski functional.
  have hz_mem_one_smul : z ∈ (1 : NNReal) • Q := by
    simpa using hz
  have hz_dom : z ∈ dom (ψ[Q]) := by
    rw [mem_withTopEffectiveDomain_iff]
    have hEgauge : egauge NNReal Q z ≤ (1 : ENNReal) :=
      egauge_le_of_mem_smul hz_mem_one_smul
    have hNotTop : egauge NNReal Q z ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) hEgauge
    exact minkowskiFunctional_lt_top_of_egauge_ne_top Q hNotTop
  -- On finite points the Minkowski functional agrees with the canonical real-valued gauge.
  rw [minkowskiFunctional_eq_gauge hz_dom]
  exact_mod_cast gauge_le_one_of_mem hz

/-- At a finite point `x`, the subdifferential of the Minkowski functional of `Q` consists
of the polar vectors whose pairing with `x` equals the Minkowski value. -/
theorem subdifferential_minkowskiFunctional_eq_polar_touching
    {x : E} (hx : x ∈ dom (ψ[Q])) :
    ∂ ψ[Q](x) = Qᵒ⊙ ∩ {g | (inner ℝ g x : WithTop ℝ) = ψ[Q] x} := by
  ext g
  constructor
  · intro hg
    have hsub : IsSubgradientAt (ψ[Q]) x g := mem_subdifferential_iff.mp hg
    -- Extract one scaling witness from finiteness of `ψ[Q] x`; this gives the nonemptiness of `Q`.
    have hx_witness : ∃ c : NNReal, x ∈ c • Q := by
      by_contra hfalse
      have he_top : egauge NNReal Q x = ⊤ := by
        rw [egauge_eq_top]
        intro c
        exact fun hxc ↦ hfalse ⟨c, hxc⟩
      have hpsi_lt_top : ψ[Q] x < ⊤ := by
        simpa [mem_withTopEffectiveDomain_iff] using hx
      have hxtop : ψ[Q] x = ⊤ := by
        change
          (if egauge NNReal Q x = ⊤ then ⊤ else (((egauge NNReal Q x).toReal : ℝ) : WithTop ℝ)) =
            ⊤
        simp [he_top]
      simp [hxtop] at hpsi_lt_top
    have hQ_nonempty : Q.Nonempty := by
      rcases hx_witness with ⟨c, z, hz, _⟩
      exact ⟨z, hz⟩
    -- The origin is finite because a nonempty set always contains `0` in its zero scaling.
    have hzero_dom : (0 : E) ∈ dom (ψ[Q]) := by
      rw [mem_withTopEffectiveDomain_iff]
      rcases hQ_nonempty with ⟨z, hz⟩
      have hzero_mem : (0 : E) ∈ (0 : NNReal) • Q := by
        refine ⟨z, hz, ?_⟩
        simp
      have hEgauge : egauge NNReal Q (0 : E) ≤ (0 : ENNReal) :=
        egauge_le_of_mem_smul hzero_mem
      have hNotTop : egauge NNReal Q (0 : E) ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) hEgauge
      exact minkowskiFunctional_lt_top_of_egauge_ne_top Q hNotTop
    have hx_scaled_dom : ∀ {t : ℝ}, 0 ≤ t → t • x ∈ dom (ψ[Q]) := by
      intro t ht
      rw [mem_withTopEffectiveDomain_iff]
      rcases hx_witness with ⟨c, z, hz, hxc⟩
      let tc : NNReal := ⟨t, ht⟩ * c
      have hscaled_mem : t • ((c : NNReal) • z) ∈ tc • Q := by
        refine ⟨z, hz, ?_⟩
        change (((tc : NNReal) : ℝ) • z) = t • ((c : NNReal) • z)
        rw [NNReal.smul_def, smul_smul]
        have htc : ((tc : NNReal) : ℝ) = t * (c : ℝ) := by
          rw [show ((tc : NNReal) : ℝ) = ((⟨t, ht⟩ : NNReal) : ℝ) * (c : ℝ) by rfl]
        rw [htc]
      have hEgauge : egauge NNReal Q (t • ((c : NNReal) • z)) ≤ (tc : ENNReal) :=
        egauge_le_of_mem_smul hscaled_mem
      have hx_eq : x = (c : ℝ) • z := by
        simpa [NNReal.smul_def] using hxc.symm
      have hEgauge_tx : egauge NNReal Q (t • x) ≤ (tc : ENNReal) := by
        calc
          egauge NNReal Q (t • x) = egauge NNReal Q (t • ((c : ℝ) • z)) := by rw [hx_eq]
          _ = egauge NNReal Q (t • ((c : NNReal) • z)) := by simp [NNReal.smul_def]
          _ ≤ (tc : ENNReal) := hEgauge
      have hNotTop : egauge NNReal Q (t • x) ≠ ⊤ := by
        exact ne_top_of_le_ne_top (by simp) hEgauge_tx
      exact minkowskiFunctional_lt_top_of_egauge_ne_top Q hNotTop
    have hpsi_zero : ψ[Q] (0 : E) = 0 := by
      rw [minkowskiFunctional_eq_gauge hzero_dom]
      simp [gauge_zero]
    -- Test the subgradient inequality at `0` and at `2x` to pin down the touching equality.
    have hineq_zero := hsub.2 hzero_dom
    have hpair_ge_real : gauge Q x ≤ inner ℝ g x := by
      have hineq_zero' :
          (((0 : ℝ) : WithTop ℝ) ≥ ((gauge Q x + inner ℝ g (-x) : ℝ) : WithTop ℝ)) := by
        simpa [hpsi_zero, minkowskiFunctional_eq_gauge hx] using hineq_zero
      have hineq_zero_real : 0 ≥ gauge Q x + inner ℝ g (-x) := by
        exact_mod_cast hineq_zero'
      have haux : gauge Q x - inner ℝ g x ≤ 0 := by
        simpa using hineq_zero_real
      linarith
    have htwo_nonneg : 0 ≤ (2 : ℝ) := by norm_num
    have htwo_dom : (2 : ℝ) • x ∈ dom (ψ[Q]) := hx_scaled_dom htwo_nonneg
    have hineq_two := hsub.2 htwo_dom
    have htwo_sub : (2 : ℝ) • x - x = x := by
      simp [two_smul]
    rw [htwo_sub] at hineq_two
    have hpair_le_real : inner ℝ g x ≤ gauge Q x := by
      have hineq_two' :
          (((2 * gauge Q x : ℝ) : WithTop ℝ) ≥ ((gauge Q x + inner ℝ g x : ℝ) : WithTop ℝ)) := by
        simpa [minkowskiFunctional_eq_gauge hx, minkowskiFunctional_eq_gauge htwo_dom,
          gauge_smul_of_nonneg htwo_nonneg, smul_eq_mul] using hineq_two
      have hineq_two_real : 2 * gauge Q x ≥ gauge Q x + inner ℝ g x := by
        exact_mod_cast hineq_two'
      linarith
    have hpair_eq_real : inner ℝ g x = gauge Q x := by
      linarith
    -- Once the touching value is known, the `y ∈ Q` test yields the polar inequalities.
    have hg_polar : g ∈ Qᵒ⊙ := by
      rw [Set.mem_polarSet_iff_forall_inner_left_le_one]
      intro z hz
      have hz_dom : z ∈ dom (ψ[Q]) := by
        rw [mem_withTopEffectiveDomain_iff]
        have hz_lt_top : ψ[Q] z < ⊤ := by
          exact lt_of_le_of_lt (minkowskiFunctional_le_one_of_mem Q hz) (by norm_num)
        exact hz_lt_top
      have hineq_z := hsub.2 hz_dom
      have hineq_z' :
          (((gauge Q z : ℝ) : WithTop ℝ) ≥ ((gauge Q x + inner ℝ g (z - x) : ℝ) : WithTop ℝ)) := by
        simpa [minkowskiFunctional_eq_gauge hz_dom, minkowskiFunctional_eq_gauge hx] using hineq_z
      have hineq_z_real : gauge Q z ≥ gauge Q x + inner ℝ g (z - x) := by
        exact_mod_cast hineq_z'
      have hz_le_one : gauge Q z ≤ 1 := by
        exact gauge_le_one_of_mem hz
      have hz_pair : inner ℝ g z ≤ gauge Q z := by
        calc
          inner ℝ g z = inner ℝ g x + inner ℝ g (z - x) := by
            simp [inner_sub_right]
          _ = gauge Q x + inner ℝ g (z - x) := by
            rw [hpair_eq_real]
          _ ≤ gauge Q z := hineq_z_real
      exact hz_pair.trans hz_le_one
    have hpair_eq : (inner ℝ g x : WithTop ℝ) = ψ[Q] x := by
      rw [minkowskiFunctional_eq_gauge hx]
      exact_mod_cast hpair_eq_real
    exact ⟨hg_polar, hpair_eq⟩
  · rintro ⟨hg_polar, hpair_eq⟩
    refine mem_subdifferential_iff.mpr ?_
    refine ⟨hx, ?_⟩
    intro y hy
    -- Replace the target affine support inequality by the polar upper bound at `y`.
    have hineq :=
      MinkowskiFunctional.inner_le_of_mem_polarSet Q hg_polar hy
    have hsum_real : inner ℝ g x + inner ℝ g (y - x) = inner ℝ g y := by
      simp [inner_sub_right]
    have hsum :
        (inner ℝ g x : WithTop ℝ) + (inner ℝ g (y - x) : WithTop ℝ) =
          (inner ℝ g y : WithTop ℝ) := by
      exact_mod_cast hsum_real
    calc
      ψ[Q] y ≥ (inner ℝ g y : WithTop ℝ) := hineq
      _ = (inner ℝ g x : WithTop ℝ) + (inner ℝ g (y - x) : WithTop ℝ) := by
        rw [hsum.symm]
      _ = ψ[Q] x + (inner ℝ g (y - x) : WithTop ℝ) := by
        rw [hpair_eq]

/-- For a closed convex set `Q` containing zero in a finite-dimensional real seminormed
inner-product space, the subdifferential of its Minkowski functional at zero is its polar set. -/
theorem subdifferential_minkowskiFunctional_zero_eq_polarSet
    [FiniteDimensional ℝ E]
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (h0Q : (0 : E) ∈ Q) :
    ∂ ψ[Q](0) = Qᵒ⊙ := by
  have _ : IsClosed Q := hQ_closed
  have _ : Convex ℝ Q := hQ_convex
  have hQ_dom_zero : (0 : E) ∈ dom (ψ[Q]) := by
    rw [mem_withTopEffectiveDomain_iff]
    exact lt_of_le_of_lt (minkowskiFunctional_le_one_of_mem Q h0Q) (by norm_num)
  ext g
  constructor
  · intro hg
    have hsub : IsSubgradientAt (ψ[Q]) 0 g := mem_subdifferential_iff.mp hg
    have hpsi_zero : ψ[Q] (0 : E) = 0 := by
      rw [minkowskiFunctional_eq_gauge hQ_dom_zero]
      simp [gauge_zero]
    rw [Set.mem_polarSet_iff_forall_inner_left_le_one]
    intro z hz
    have hz_dom : z ∈ dom (ψ[Q]) := by
      rw [mem_withTopEffectiveDomain_iff]
      exact lt_of_le_of_lt (minkowskiFunctional_le_one_of_mem Q hz) (by norm_num)
    have hineq := hsub.2 hz_dom
    rw [hpsi_zero, zero_add, sub_zero] at hineq
    have hpsi_le : ψ[Q] z ≤ (1 : WithTop ℝ) :=
      minkowskiFunctional_le_one_of_mem Q hz
    exact_mod_cast (hineq.trans hpsi_le)
  · intro hg
    refine mem_subdifferential_iff.mpr ?_
    refine ⟨hQ_dom_zero, ?_⟩
    intro y hy
    have hpsi_zero : ψ[Q] (0 : E) = 0 := by
      rw [minkowskiFunctional_eq_gauge hQ_dom_zero]
      simp [gauge_zero]
    have hineq :=
      MinkowskiFunctional.inner_le_of_mem_polarSet Q hg hy
    simpa [hpsi_zero, sub_zero] using hineq

/-- For a closed convex set `Q` containing zero in a finite-dimensional real seminormed
inner-product space, the subdifferential of its Minkowski functional at a finite point is
the set of active indices for the supremum of polar pairings. -/
theorem subdifferential_minkowskiFunctional_eq_activePolarIndices
    {x : E} [FiniteDimensional ℝ E]
    (hQ_closed : IsClosed Q)
    (hQ_convex : Convex ℝ Q)
    (h0Q : (0 : E) ∈ Q)
    (hx : x ∈ dom (ψ[Q])) :
    ∂ ψ[Q](x) =
      pointwiseSupremumOnActiveIndices (Qᵒ⊙) (fun y g : E ↦ (inner ℝ g y : WithTop ℝ)) x := by
  rw [MinkowskiFunctional.activePolarIndices_eq_touching Q hQ_closed hQ_convex h0Q hx]
  exact subdifferential_minkowskiFunctional_eq_polar_touching Q hx

end WithTopConvexAnalysis
