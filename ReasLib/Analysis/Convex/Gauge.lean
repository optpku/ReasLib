/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Convex.EGauge
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Basic.NNReal.Basic
public import ReasLib.Analysis.Convex.WithTopFunction
public import ReasLib.Analysis.Convex.EffectiveDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gauges and Minkowski functionals

The gauge of a set is described by the infimum of scales whose dilates
contain the given vector. This module relates the real, extended-real,
and `WithTop ℝ` versions, including their agreement under absorbency.
For a convex set containing zero in its interior, the Minkowski gauge
is finite and continuous, the real gauge is convex and positively
homogeneous, and the strict unit sublevel set is the interior. If the
set is also closed, the weak unit sublevel set recovers the set itself.

The module also gives convexity of the extended-real gauge's epigraph,
its scaling laws, and an upper bound on the gauge of a finite
nonnegative combination by the corresponding combination of gauges.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 4, 5, and 15.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone
  Operator Theory in Hilbert Spaces* (2017), Chapter 8.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic
  Course* (2004), Chapter 3.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer
  Programming* (2014), Section 6.3.2.
-/

@[expose] public section

open scoped Pointwise

/-- The real gauge of `C` at `x` is the infimum of the nonnegative scales for
which a scaled vector of `C` equals `x`. -/
theorem gauge_eq_sInf_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (x : E) :
    gauge C x = sInf {r : ℝ | 0 ≤ r ∧ ∃ y ∈ C, x = r • y} := by
  by_cases hx : x = 0
  · subst x
    rw [gauge_zero]
    by_cases hzero : (0 : E) ∈ C
    · have hscales : {r : ℝ | 0 ≤ r ∧ ∃ y ∈ C, (0 : E) = r • y} = Set.Ici 0 := by
        ext r
        exact ⟨fun hr => hr.1, fun hr => ⟨hr, 0, hzero, (smul_zero r).symm⟩⟩
      rw [hscales, isLeast_Ici.csInf_eq]
    · by_cases hC : C.Nonempty
      · obtain ⟨y, hy⟩ := hC
        have hscales : {r : ℝ | 0 ≤ r ∧ ∃ z ∈ C, (0 : E) = r • z} = {0} := by
          ext r
          constructor
          · rintro ⟨_, z, hz, heq⟩
            exact Set.mem_singleton_iff.mpr
              ((smul_eq_zero.mp heq.symm).resolve_right fun hz0 => hzero (hz0 ▸ hz))
          · intro hr
            rcases Set.mem_singleton_iff.mp hr with rfl
            exact ⟨le_rfl, y, hy, (zero_smul ℝ y).symm⟩
        rw [hscales, csInf_singleton]
      · rw [Set.not_nonempty_iff_eq_empty.mp hC]
        simp [Real.sInf_empty]
  · rw [gauge_def]
    congr 1
    ext r
    change (0 < r ∧ x ∈ r • C) ↔ (0 ≤ r ∧ ∃ y ∈ C, x = r • y)
    constructor
    · rintro ⟨hr, hmem⟩
      obtain ⟨y, hy, heq⟩ := Set.mem_smul_set.mp hmem
      exact ⟨hr.le, y, hy, heq.symm⟩
    · rintro ⟨hr, y, hy, heq⟩
      refine ⟨lt_of_le_of_ne hr ?_, Set.mem_smul_set.mpr ⟨y, hy, heq.symm⟩⟩
      intro hr0
      exact hx (heq.trans (hr0 ▸ zero_smul ℝ y))

/-- If every point belongs to a nonnegative scaling of `C`, the extended-real infimum
of the nonnegative scales whose scaled image of `C` contains `x` is the real gauge
at `x` coerced to `EReal`. -/
theorem sInf_nonnegScales_eq_coe_gauge {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hCabs : ∀ x : E, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C) :
    ∀ x : E,
      sInf ((fun r : ℝ => (r : EReal)) ''
        {r : ℝ | 0 ≤ r ∧ x ∈ (fun y => r • y) '' C}) = (gauge C x : EReal) := by
  intro x
  let scales : Set ℝ := {r : ℝ | 0 ≤ r ∧ x ∈ (fun y => r • y) '' C}
  have hgauge : gauge C x = sInf scales := by
    rw [gauge_eq_sInf_nonneg]
    congr 1
    ext r
    change (0 ≤ r ∧ ∃ y ∈ C, x = r • y) ↔ (0 ≤ r ∧ ∃ y ∈ C, r • y = x)
    exact and_congr_right (fun _ => exists_congr (fun _ =>
      and_congr_right (fun _ => eq_comm)))
  have hnonempty : scales.Nonempty := hCabs x
  have hbounded : BddBelow scales := ⟨0, fun _ hr => hr.1⟩
  change sInf ((fun r : ℝ => (r : EReal)) '' scales) = (gauge C x : EReal)
  rw [hgauge]
  refine le_antisymm (le_of_not_gt ?_) (le_sInf ?_)
  · intro hlt
    obtain ⟨r, hr₁, hr₂⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨t, ht, htr⟩ := exists_lt_of_csInf_lt hnonempty (EReal.coe_lt_coe_iff.mp hr₁)
    have hInf : sInf ((fun r : ℝ => (r : EReal)) '' scales) ≤ (t : EReal) :=
      sInf_le ⟨t, ht, rfl⟩
    exact (not_lt_of_ge hInf) ((EReal.coe_lt_coe_iff.mpr htr).trans hr₂)
  · rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbounded hr)

variable {p : ℕ}

/-- If a set in `Fin p → ℝ` contains the origin in its interior, every point is
contained in a positive scalar multiple of the set. -/
theorem exists_pos_smul_mem_of_zero_mem_interior
    {K : Set (Fin p → ℝ)} (hK_zero : (0 : Fin p → ℝ) ∈ interior K) (r : Fin p → ℝ) :
    ∃ t : ℝ, 0 < t ∧ r ∈ t • K := by
  have hK_nhds : K ∈ nhds (0 : Fin p → ℝ) := mem_interior_iff_mem_nhds.1 hK_zero
  have hK_abs : Absorbent ℝ K := absorbent_nhds_zero hK_nhds
  have hK_nonempty : {t : ℝ | 0 < t ∧ r ∈ t • K}.Nonempty := hK_abs.gauge_set_nonempty
  simpa [Set.nonempty_def] using hK_nonempty

/-- If `0` lies in the interior of a convex set, then the set is absorbing. -/
theorem Convex.nonneg_smul_cover_of_zero_mem_interior {n : ℕ} {C : Set (Fin n → ℝ)} (_hCconv : Convex ℝ C)
    (hC0 : (0 : Fin n → ℝ) ∈ interior C) :
    ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C := by
  intro x
  obtain ⟨r, hr, hx⟩ := exists_pos_smul_mem_of_zero_mem_interior hC0 x
  exact ⟨r, hr.le, Set.mem_smul_set.mp hx⟩

/-- For a convex set containing the origin in its interior, its gauge is less
than one exactly at the points of the set's interior. -/
theorem gauge_lt_one_iff_mem_interior_of_convex_of_zero_mem_interior
    {K : Set (Fin p → ℝ)} (hK_convex : Convex ℝ K)
    (hK_zero : (0 : Fin p → ℝ) ∈ interior K) {r : Fin p → ℝ} :
    gauge K r < 1 ↔ r ∈ interior K := by
  have hK_nhds : K ∈ nhds (0 : Fin p → ℝ) := mem_interior_iff_mem_nhds.1 hK_zero
  rw [gauge_lt_one_iff_mem_interior hK_convex hK_nhds]

/-- For a closed convex set containing the origin in its interior, its gauge is
at most one exactly at the points of the set. -/
theorem gauge_le_one_iff_mem_of_isClosed_of_convex_of_zero_mem_interior
    {K : Set (Fin p → ℝ)} (hK_closed : IsClosed K) (hK_convex : Convex ℝ K)
    (hK_zero : (0 : Fin p → ℝ) ∈ interior K) {r : Fin p → ℝ} :
    gauge K r ≤ 1 ↔ r ∈ K := by
  have hK_nhds : K ∈ nhds (0 : Fin p → ℝ) := mem_interior_iff_mem_nhds.1 hK_zero
  rw [gauge_le_one_iff_mem_closure hK_convex hK_nhds, hK_closed.closure_eq]

/-- A closed convex set containing the origin in its interior is the unit
sublevel set of its real gauge. -/
theorem gauge_unitBall_eq {n : ℕ} {C : Set (Fin n → ℝ)} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hC0 : (0 : Fin n → ℝ) ∈ interior C) :
    {x | gauge C x ≤ 1} = C :=
  Set.ext fun _ =>
    gauge_le_one_iff_mem_of_isClosed_of_convex_of_zero_mem_interior hC_closed hC_conv hC0

noncomputable section

open scoped Topology ENNReal NNReal WithTopConvexAnalysis

universe u

/-- The Minkowski gauge of `C` sends `x` to the extended real infimum of the strictly positive
real scales `ξ` such that `x ∈ ξ • C`. It takes the value `+∞` if no such scale exists. -/
noncomputable def minkowskiGauge {H : Type u} [SMul ℝ H] (C : Set H) : H → EReal :=
  fun x ↦ sInf (Real.toEReal '' {ξ : ℝ | 0 < ξ ∧ x ∈ ξ • C})

/-- The Minkowski gauge of `C` at `x` equals the infimum in `EReal` of the strictly positive
real scales whose multiples of `C` contain `x`. -/
theorem minkowskiGauge_eq_sInf {H : Type u} [SMul ℝ H] (C : Set H) (x : H) :
    minkowskiGauge C x = sInf (Real.toEReal '' {ξ : ℝ | 0 < ξ ∧ x ∈ ξ • C}) := by
  rfl

/-- The `WithTop ℝ`-valued Minkowski functional reads the finite values of `egauge ℝ≥0 Q` as real
numbers and takes the value `⊤` when no nonnegative scaling of `Q` contains the point. -/
abbrev minkowskiFunctional {F : Type u} [SMul ℝ F] (Q : Set F) : F → WithTop ℝ :=
  fun x ↦
    if egauge ℝ≥0 Q x = ⊤ then ⊤ else ((egauge ℝ≥0 Q x).toReal : WithTop ℝ)

namespace MinkowskiFunctional

scoped notation:max "ψ[" Q "]" => minkowskiFunctional Q

end MinkowskiFunctional

open scoped MinkowskiFunctional

section GaugeBridge

variable {F : Type u}
variable [AddCommGroup F] [Module ℝ F]

/-- On the effective domain `dom (ψ[Q])`, the Minkowski functional agrees with the real-valued
gauge, coerced to `WithTop ℝ`. -/
theorem minkowskiFunctional_eq_gauge
    {Q : Set F} {x : F} (hx : x ∈ dom (ψ[Q])) :
    ψ[Q] x = (gauge Q x : WithTop ℝ) := by
  -- Read the finite `WithTop` value as a real number before comparing with the canonical gauge.
  let e : ℝ≥0∞ := egauge ℝ≥0 Q x
  have he_ne_top : e ≠ ⊤ := by
    intro he_top
    have : ψ[Q] x = ⊤ := by
      simp [minkowskiFunctional, e, he_top]
    exact (ne_of_lt hx) this
  have hrealpart : withTopRealPart (ψ[Q]) x = e.toReal := by
    apply WithTop.coe_injective
    rw [coe_withTopRealPart hx]
    simp [minkowskiFunctional, e, he_ne_top]
  have hreal_eq_gauge : e.toReal = gauge Q x := by
    by_cases hs : {r : ℝ | 0 < r ∧ x ∈ r • Q}.Nonempty
    · have hlower : e.toReal ≤ gauge Q x := by
        -- Every positive scale witnessing membership bounds the extended gauge from above.
        have hs' : {r ∈ Set.Ioi (0 : ℝ) | x ∈ r • Q}.Nonempty := by
          rcases hs with ⟨r, hr, hxr⟩
          exact ⟨r, hr, hxr⟩
        rw [gauge_def]
        refine le_csInf hs' ?_
        intro r hr
        let c : ℝ≥0 := ⟨r, le_of_lt hr.1⟩
        have he_le : e ≤ (c : ℝ≥0∞) := by
          have hc_mem : x ∈ c • Q := by
            exact hr.2
          exact egauge_le_of_mem_smul (𝕜 := ℝ≥0) (c := c) hc_mem
        have htoReal : e.toReal ≤ r := by
          exact ENNReal.toReal_mono ENNReal.coe_ne_top he_le
        exact htoReal
      have hupper : gauge Q x ≤ e.toReal := by
        -- Approximate the infimum defining `egauge` by an actual scaling witness.
        refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        let r : ℝ≥0 := ⟨e.toReal + ε, add_nonneg ENNReal.toReal_nonneg hε.le⟩
        have he_lt : e < (r : ℝ≥0∞) := by
          have htoReal_lt : e.toReal < (r : ℝ) := by
            change e.toReal < e.toReal + ε
            exact lt_add_of_pos_right e.toReal hε
          exact (ENNReal.toReal_lt_toReal he_ne_top ENNReal.coe_ne_top).1 htoReal_lt
        rcases egauge_lt_iff.1 he_lt with ⟨c, hxc, hc_lt⟩
        have hc_real : (c : ℝ) < e.toReal + ε := by
          exact NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hc_lt)
        exact (gauge_le_of_mem c.2 hxc).trans_lt hc_real
      exact le_antisymm hlower hupper
    · have hgauge_zero : gauge Q x = 0 := by
        -- If no positive scaling contains `x`, then the gauge infimum is taken over the empty set.
        have hempty : {r ∈ Set.Ioi (0 : ℝ) | x ∈ r • Q} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.2
          intro r hr
          exact hs ⟨r, hr.1, hr.2⟩
        rw [gauge_def, hempty, Real.sInf_empty]
      have hx_zero : x ∈ (0 : ℝ≥0) • Q := by
        by_contra hx_zero
        have he_top : e = ⊤ := by
          simpa [e] using
            (egauge_eq_top (𝕜 := ℝ≥0) (s := Q) (x := x)).2 fun c ↦ by
              rcases eq_or_lt_of_le c.2 with hc0 | hc
              · have hc0' : c = 0 := NNReal.eq (by simpa using hc0.symm)
                subst hc0'
                simpa using hx_zero
              · intro hxc
                exact hs ⟨(c : ℝ), hc, hxc⟩
        exact he_ne_top he_top
      have he_zero : e = 0 := by
        have he_le_zero : e ≤ 0 := by
          have h0 : egauge ℝ≥0 Q x ≤ ‖(0 : ℝ≥0)‖ₑ :=
            egauge_le_of_mem_smul (𝕜 := ℝ≥0) (c := (0 : ℝ≥0)) hx_zero
          have hnorm_zero : ‖(0 : ℝ≥0)‖ₑ = (0 : ℝ≥0∞) := by
            rfl
          rw [hnorm_zero] at h0
          simpa [e] using h0
        exact le_antisymm he_le_zero bot_le
      simp [he_zero, hgauge_zero]
  -- Coercing the finite real part back to `WithTop ℝ` gives the desired source-to-canonical bridge.
  calc
    ψ[Q] x = ((withTopRealPart (ψ[Q]) x : ℝ) : WithTop ℝ) := (coe_withTopRealPart hx).symm
    _ = (e.toReal : WithTop ℝ) := by rw [hrealpart]
    _ = (gauge Q x : WithTop ℝ) := by rw [hreal_eq_gauge]

end GaugeBridge

section

variable {E : Type u} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
  [ContinuousSMul ℝ E]

/-- If `0` lies in the interior of `Q`, then the Minkowski functional of `Q` is finite
everywhere. -/
theorem dom_minkowskiFunctional_eq_univ_of_zero_mem_interior
    {Q : Set E} (hQ_zero : (0 : E) ∈ interior Q) :
    dom (ψ[Q]) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  -- Interior at the origin gives absorbency, so some positive scaling of `Q` contains `x`.
  have hQ_absorbent : Absorbent ℝ Q :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hQ_zero)
  obtain ⟨r, hr_pos, hxr⟩ := hQ_absorbent.gauge_set_nonempty (x := x)
  have he_ne_top : egauge ℝ≥0 Q x ≠ ⊤ := by
    intro he_top
    rw [egauge_eq_top] at he_top
    exact he_top ⟨r, hr_pos.le⟩ hxr
  -- Finite extended gauge means the `WithTop ℝ`-valued Minkowski functional is finite as well.
  simp [minkowskiFunctional, he_ne_top]

/-- If `0` lies in the interior of `Q`, then the Minkowski functional agrees everywhere with
the real-valued gauge, coerced to `WithTop ℝ`. -/
theorem minkowskiFunctional_eq_gauge_of_zero_mem_interior
    {Q : Set E} (hQ_zero : (0 : E) ∈ interior Q) (x : E) :
    ψ[Q] x = (gauge Q x : WithTop ℝ) := by
  have hx : x ∈ dom (ψ[Q]) := by
    rw [dom_minkowskiFunctional_eq_univ_of_zero_mem_interior hQ_zero]
    exact Set.mem_univ x
  exact minkowskiFunctional_eq_gauge hx

/-- The real-valued gauge of a convex set containing `0` in its interior is positively
homogeneous of degree one and convex on the whole space. -/
theorem gauge_posHom_and_convexOn_univ_of_convex_zero_mem_interior
    {Q : Set E} (hQ_convex : Convex ℝ Q) (hQ_zero : (0 : E) ∈ interior Q) :
    IsPositivelyHomogeneousOn 1 Set.univ (gauge Q) ∧
      ConvexOn ℝ Set.univ (gauge Q) := by
  have hQ_absorbent : Absorbent ℝ Q :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hQ_zero)
  constructor
  · refine {
      smul_mem := by
        intro x _ τ
        simp
      map_smul := by
        intro x _ τ
        rw [NNReal.smul_def, gauge_smul_of_nonneg (s := Q) (a := (τ : ℝ)) τ.2 x]
        have hτ : (τ : ℝ).rpow (1 : ℝ) = (τ : ℝ) := by
          exact Real.rpow_one (τ : ℝ)
        rw [hτ] }
    -- Positive homogeneity is exactly the canonical scaling law for the gauge.
  · refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb _
    -- Gauge subadditivity bounds the convex combination after scaling.
    calc
      gauge Q (a • x + b • y) ≤ gauge Q (a • x) + gauge Q (b • y) :=
        gauge_add_le hQ_convex hQ_absorbent _ _
      _ = a • gauge Q x + b • gauge Q y := by
        rw [gauge_smul_of_nonneg ha x, gauge_smul_of_nonneg hb y]

/-- If `Q` is convex and contains `0` in its interior, the everywhere-finite real
representative `withTopRealPart (ψ[Q])` of its Minkowski functional is positively homogeneous
of degree one and convex on the whole ambient real topological vector space. -/
theorem minkowskiFunctional_posHom_and_convexOn_univ_of_convex_zero_mem_interior
    {Q : Set E} (hQ_convex : Convex ℝ Q) (hQ_zero : (0 : E) ∈ interior Q) :
    IsPositivelyHomogeneousOn 1 Set.univ (withTopRealPart (ψ[Q])) ∧
      ConvexOn ℝ Set.univ (withTopRealPart (ψ[Q])) := by
  -- Transport the canonical gauge properties through the everywhere-finite pointwise equality.
  have hEq : withTopRealPart (ψ[Q]) = gauge Q := by
    funext x
    have hx : x ∈ dom (ψ[Q]) := by
      rw [dom_minkowskiFunctional_eq_univ_of_zero_mem_interior hQ_zero]
      exact Set.mem_univ x
    apply WithTop.coe_injective
    rw [coe_withTopRealPart hx, minkowskiFunctional_eq_gauge_of_zero_mem_interior hQ_zero]
  rw [hEq]
  exact gauge_posHom_and_convexOn_univ_of_convex_zero_mem_interior hQ_convex hQ_zero

end

end

section

open Set

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- The extended-real Minkowski gauge of `C` at `x` is the infimum of the strictly positive
scales `ξ` with `x ∈ ξ • C`. It equals `⊤` if no such scale exists. -/
noncomputable def erealGauge (C : Set H) : H → EReal :=
  fun x ↦ sInf (Real.toEReal '' {ξ : ℝ | 0 < ξ ∧ x ∈ ξ • C})

/-- Every Minkowski gauge value is nonnegative because the defining
infimum ranges over positive real scalars only. -/
theorem erealGauge_nonneg (C : Set H) (x : H) :
    0 ≤ erealGauge C x := by
  -- Rewrite the infimum over an image as an iterated infimum over admissible positive scalars.
  rw [erealGauge, sInf_image]
  refine le_iInf ?_
  intro ξ
  refine le_iInf ?_
  intro hξ
  exact EReal.coe_nonneg.2 hξ.1.le

/-- For an absorbent set `C`, the extended-real Minkowski gauge agrees at every point
with the real-valued gauge coerced to `EReal`. -/
theorem minkowskiGauge_eq_coe_gauge_of_absorbent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C : Set E) (hC : Absorbent ℝ C) (x : E) :
    minkowskiGauge C x = (gauge C x : EReal) := by
  rw [minkowskiGauge_eq_sInf, gauge_def]
  let scales : Set ℝ := {r : ℝ | 0 < r ∧ x ∈ r • C}
  change sInf (Real.toEReal '' scales) = (↑(sInf scales) : EReal)
  have hnonempty : scales.Nonempty := hC.gauge_set_nonempty
  have hbounded : BddBelow scales := ⟨0, fun _ hr ↦ hr.1.le⟩
  refine le_antisymm (le_of_not_gt ?_) (le_sInf ?_)
  · intro hlt
    obtain ⟨r, hr₁, hr₂⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
    obtain ⟨ξ, hξ, hξr⟩ := exists_lt_of_csInf_lt hnonempty (EReal.coe_lt_coe_iff.mp hr₁)
    have hInf : sInf (Real.toEReal '' scales) ≤ (ξ : EReal) :=
      sInf_le ⟨ξ, hξ, rfl⟩
    exact (not_lt_of_ge hInf) ((EReal.coe_lt_coe_iff.mpr hξr).trans hr₂)
  · rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbounded hr)

/-- Nonnegativity rules out the value `-∞` for the Minkowski gauge. -/
private theorem erealGauge_ne_bot (C : Set H) (x : H) :
    erealGauge C x ≠ ⊥ := by
  -- A nonnegative extended real cannot equal `⊥`.
  intro hbot
  simpa [hbot] using erealGauge_nonneg C x

/-- On the effective domain, the gauge coincides with its real part. -/
theorem erealGauge_coe_toReal (C : Set H) {x : H} (hx : x ∈ effective_domain (erealGauge C)) :
    ((erealGauge C x).toReal : EReal) = erealGauge C x := by
  -- Domain membership gives finiteness above, while nonnegativity excludes `-∞`.
  have htop : erealGauge C x ≠ ⊤ := mem_effective_domain_iff_ne_top.mp hx
  exact EReal.coe_toReal htop (erealGauge_ne_bot C x)

/-- Any concrete scaled-set witness gives an upper bound on the gauge. -/
theorem erealGauge_le_of_mem_smul (C : Set H) {x : H} {ξ : ℝ}
    (hξ : 0 < ξ) (hx : x ∈ ξ • C) :
    erealGauge C x ≤ (ξ : EReal) := by
  -- The witness scalar belongs to the set whose infimum defines `erealGauge C x`.
  dsimp [erealGauge]
  exact sInf_le ⟨ξ, ⟨hξ, hx⟩, rfl⟩

/-- A strict real upper bound on the gauge produces an admissible
positive scalar strictly below that bound. -/
theorem exists_mem_smul_of_erealGauge_lt (C : Set H) {x : H} {r : ℝ}
    (hr : erealGauge C x < (r : EReal)) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < r ∧ x ∈ ξ • C := by
  obtain ⟨_, ⟨ξ, ⟨hξ, hx⟩, rfl⟩, hξr⟩ := sInf_lt_iff.mp hr
  exact ⟨ξ, hξ, EReal.coe_lt_coe_iff.mp hξr, hx⟩

/-- Scaling a point in `ξ • C` by `a` places it in `(a * ξ) • C`. -/
private theorem scale_mem_of_mem_smul {C : Set H} {x : H} {a ξ : ℝ} (hx : x ∈ ξ • C) :
    a • x ∈ (a * ξ) • C := by
  -- Expand the pointwise-set membership and move the outside scalar through the representation.
  rcases hx with ⟨y, hy, rfl⟩
  refine ⟨y, hy, ?_⟩
  rw [smul_smul, mul_comm]

/-- A positive witness for `a • x` in `ξ • C` descends to a witness for
`x` in `(ξ / a) • C`. -/
private theorem mem_div_smul_of_smul_mem {C : Set H} {x : H} {a ξ : ℝ} (ha : 0 < a)
    (hξ : 0 < ξ) (hx : a • x ∈ ξ • C) :
    x ∈ (ξ / a) • C := by
  -- Normalize the source membership and rewrite the target normalization to the same point of `C`.
  have hnorm : ξ⁻¹ • (a • x) ∈ C := by
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne' C (a • x)).1 hx
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (div_ne_zero hξ.ne' ha.ne') C x]
  simpa [div_eq_mul_inv, smul_smul, inv_inv, mul_comm, mul_left_comm, mul_assoc] using hnorm

/-- Positive scalar dilation of the ambient point is equivalent to
membership in the correspondingly inverse-scaled set. -/
private theorem smul_mem_iff_mem_smul_inv_set {C : Set H} {x : H} {a ξ : ℝ} (ha : 0 < a)
    (hξ : 0 < ξ) :
    a • x ∈ ξ • C ↔ x ∈ ξ • ((a⁻¹ : ℝ) • C) := by
  -- Normalize both memberships by the same positive scalar `ξ`.
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne' C (a • x)]
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne' ((a⁻¹ : ℝ) • C) x]
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ha.ne') C (ξ⁻¹ • x)]
  rw [smul_smul, smul_smul, inv_inv, mul_comm ξ⁻¹ a]

/-- Convexity of `C` combines two scaled-set witnesses into a witness for
the convex combination with the correspondingly averaged scale. -/
private theorem convex_combo_mem_smul (C : Set H) (hC : Convex ℝ C) {x y : H} {ξ η α : ℝ}
    (hx : x ∈ ξ • C) (hy : y ∈ η • C) (hξ : 0 < ξ) (hη : 0 < η) (hα : 0 < α)
    (hα_lt_one : α < 1) :
    α • x + (1 - α) • y ∈ (α * ξ + (1 - α) * η) • C := by
  -- Rewrite both witnesses through points of `C`, then apply convexity with normalized weights.
  rcases hx with ⟨u, hu, rfl⟩
  rcases hy with ⟨v, hv, rfl⟩
  refine ⟨((α * ξ) / (α * ξ + (1 - α) * η)) • u +
      (((1 - α) * η) / (α * ξ + (1 - α) * η)) • v, ?_, ?_⟩
  · have hsum_pos : 0 < α * ξ + (1 - α) * η := by
      nlinarith
    have hu_nonneg : 0 ≤ (α * ξ) / (α * ξ + (1 - α) * η) := by
      exact div_nonneg (by nlinarith) hsum_pos.le
    have hv_nonneg : 0 ≤ ((1 - α) * η) / (α * ξ + (1 - α) * η) := by
      exact div_nonneg (by nlinarith) hsum_pos.le
    have hsum :
        (α * ξ) / (α * ξ + (1 - α) * η) +
            ((1 - α) * η) / (α * ξ + (1 - α) * η) = 1 := by
      field_simp [hsum_pos.ne']
    exact hC hu hv hu_nonneg hv_nonneg hsum
  · have hsum_pos : 0 < α * ξ + (1 - α) * η := by
      nlinarith
    calc
      (α * ξ + (1 - α) * η) •
          (((α * ξ) / (α * ξ + (1 - α) * η)) • u +
            (((1 - α) * η) / (α * ξ + (1 - α) * η)) • v) =
          ((α * ξ + (1 - α) * η) * ((α * ξ) / (α * ξ + (1 - α) * η))) • u +
            ((α * ξ + (1 - α) * η) * (((1 - α) * η) / (α * ξ + (1 - α) * η))) • v := by
            rw [smul_add, smul_smul, smul_smul]
      _ = (α * ξ) • u + ((1 - α) * η) • v := by
            congr 1 <;> field_simp [hsum_pos.ne']
      _ = α • (ξ • u) + (1 - α) • (η • v) := by
            rw [smul_smul, smul_smul]

/-- For a convex set containing `0`, increasing the positive scalar only
enlarges the scaled set. -/
private theorem smul_set_mono_of_convex_zero_mem (C : Set H) (hC : Convex ℝ C)
    (h0C : (0 : H) ∈ C) {μ lam : ℝ} (hμ : 0 < μ) (hμlam : μ ≤ lam) :
    μ • C ⊆ lam • C := by
  -- Express a point of `μ • C` as a convex combination inside `λ • C`.
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  by_cases hlam : lam = 0
  · have : False := by
      linarith
    exact False.elim this
  · have hlampos : 0 < lam := by
      linarith
    refine ⟨(μ / lam) • y, ?_, ?_⟩
    · have hμlam_nonneg : 0 ≤ μ / lam := by
        positivity
      have hμlam_le_one : μ / lam ≤ 1 := by
        have hdiv : μ ≤ 1 * lam := by
          simpa using hμlam
        have hquot : μ / lam ≤ 1 := (div_le_iff₀ hlampos).2 hdiv
        simpa using hquot
      have hsum : μ / lam + (1 - μ / lam) = 1 := by
        ring
      simpa [smul_add, add_comm, add_left_comm, add_assoc, one_smul, sub_eq_add_neg, smul_smul] using
        hC hy h0C hμlam_nonneg (sub_nonneg.mpr hμlam_le_one) hsum
    · calc
        lam • ((μ / lam) • y) = (lam * (μ / lam)) • y := by
          rw [smul_smul]
        _ = μ • y := by
          congr 1
          field_simp [hlam]

/-- A strict upper bound on the gauge forces membership in the
corresponding scaled set when `C` is convex and contains `0`. -/
private theorem mem_smul_of_erealGauge_lt_aux (C : Set H) (hC : Convex ℝ C)
    (h0C : (0 : H) ∈ C) {x : H} {a : ℝ} (ha : erealGauge C x < (a : EReal)) :
    x ∈ a • C := by
  obtain ⟨ξ, hξ, hξa, hxξ⟩ := exists_mem_smul_of_erealGauge_lt C ha
  exact smul_set_mono_of_convex_zero_mem C hC h0C hξ hξa.le hxξ

/-- The extended-real Minkowski gauge of a convex set has a convex real-height epigraph. -/
theorem convex_realEpigraph_erealGauge (C : Set H) (hC : Convex ℝ C) :
    Convex ℝ (realEpigraph (erealGauge C)) := by
  rw [convex_iff_forall_pos]
  intro p hp q hq a b ha hb hab
  rcases p with ⟨x, t⟩
  rcases q with ⟨y, s⟩
  rw [mem_realEpigraph] at hp hq
  change (a • x + b • y, a * t + b * s) ∈ realEpigraph (erealGauge C)
  rw [mem_realEpigraph]
  have hb_eq : b = 1 - a := by
    linarith
  have ha_lt_one : a < 1 := by
    linarith
  -- To prove the realEpigraph inequality, it is enough to beat every real budget strictly above the
  -- target height `a * t + b * s`.
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro (r : EReal) hr
  obtain ⟨ρ, hρ_left, hρ_right⟩ := EReal.exists_between_coe_real hr
  have hρ_left_real : a * t + b * s < ρ := EReal.coe_lt_coe_iff.mp hρ_left
  let δ : ℝ := (ρ - (a * t + b * s)) / 2
  have hδpos : 0 < δ := by
    dsimp [δ]
    linarith [hρ_left_real]
  have hxt :
      erealGauge C x < ((t + δ : ℝ) : EReal) := by
    exact lt_of_le_of_lt hp (EReal.coe_lt_coe_iff.mpr (by linarith [hδpos]))
  have hys :
      erealGauge C y < ((s + δ : ℝ) : EReal) := by
    exact lt_of_le_of_lt hq (EReal.coe_lt_coe_iff.mpr (by linarith [hδpos]))
  rcases exists_mem_smul_of_erealGauge_lt C hxt with ⟨ξ, hξpos, hξlt, hxξ⟩
  rcases exists_mem_smul_of_erealGauge_lt C hys with ⟨η, hηpos, hηlt, hyη⟩
  -- Combine endpoint witnesses inside `C`, then push the combined scale back to the gauge.
  have hmem :
      a • x + b • y ∈ (a * ξ + b * η) • C := by
    simpa [hb_eq] using
      (convex_combo_mem_smul C hC hxξ hyη hξpos hηpos ha ha_lt_one)
  have hle :
      erealGauge C (a • x + b • y) ≤ ((a * ξ + b * η : ℝ) : EReal) :=
    erealGauge_le_of_mem_smul C (by nlinarith) hmem
  have hltρ : a * ξ + b * η < ρ := by
    have hxlt' : a * ξ < a * (t + δ) :=
      mul_lt_mul_of_pos_left hξlt ha
    have hylt' : b * η < b * (s + δ) :=
      mul_lt_mul_of_pos_left hηlt hb
    have hsum_lt : a * ξ + b * η < a * (t + δ) + b * (s + δ) := by
      linarith
    have hbudget_lt : a * (t + δ) + b * (s + δ) < ρ := by
      dsimp [δ]
      nlinarith [hρ_left_real, hab]
    exact lt_trans hsum_lt hbudget_lt
  exact le_of_lt (lt_of_le_of_lt hle (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hltρ) hρ_right.le))

/-- If `0 ∈ C`, then the Minkowski gauge of `C` vanishes at the origin. -/
theorem erealGauge_zero (C : Set H) (h0C : (0 : H) ∈ C) :
    erealGauge C 0 = 0 := by
  refine le_antisymm ?_ (erealGauge_nonneg C 0)
  -- Every real budget above `0` already contains an admissible positive witness for the origin.
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro (r : EReal) hr
  obtain ⟨ξ, hξpos, hξlt⟩ := EReal.exists_between_coe_real (x := (0 : EReal)) hr
  have hξpos_real : 0 < ξ := EReal.coe_pos.mp hξpos
  have hmem : (0 : H) ∈ ξ • C := by
    refine ⟨0, h0C, ?_⟩
    simp
  have hle : erealGauge C 0 ≤ (ξ : EReal) := erealGauge_le_of_mem_smul C hξpos_real hmem
  exact le_of_lt (lt_of_le_of_lt hle hξlt)

/-- The extended-real Minkowski gauge is homogeneous of degree one for strictly positive real
scalars, including at points with value `⊤`. -/
theorem erealGauge_smul (C : Set H) {x : H} {a : ℝ} (ha : 0 < a) :
    erealGauge C (a • x) = (a : EReal) * erealGauge C x := by
  refine le_antisymm ?_ ?_
  · -- Any real budget above `a * erealGauge C x` yields a scaled witness for `a • x`.
    refine le_of_forall_gt_imp_ge_of_dense ?_
    intro (r : EReal) hr
    obtain ⟨ρ, hρ_left, hρ_right⟩ := EReal.exists_between_coe_real hr
    have hxdom : x ∈ effective_domain (erealGauge C) := by
      apply mem_effective_domain_iff_ne_top.mpr
      intro htop
      rw [htop, EReal.coe_mul_top_of_pos ha] at hρ_left
      exact (not_lt_of_ge le_top) hρ_left
    have hmx : (((erealGauge C x).toReal : ℝ) : EReal) = erealGauge C x :=
      erealGauge_coe_toReal C hxdom
    have hbudget : erealGauge C x < ((ρ / a : ℝ) : EReal) := by
      rw [← hmx]
      apply EReal.coe_lt_coe_iff.2
      have hmul_lt : a * (erealGauge C x).toReal < ρ := by
        have hρ_left' : ((a * (erealGauge C x).toReal : ℝ) : EReal) < (ρ : EReal) := by
          calc
            ((a * (erealGauge C x).toReal : ℝ) : EReal) =
                (a : EReal) * (((erealGauge C x).toReal : ℝ) : EReal) := by
                  rw [EReal.coe_mul]
            _ = (a : EReal) * erealGauge C x := by
                  rw [hmx]
            _ < (ρ : EReal) := hρ_left
        exact EReal.coe_lt_coe_iff.1 hρ_left'
      exact (lt_div_iff₀ ha).2 (by simpa [mul_comm] using hmul_lt)
    rcases exists_mem_smul_of_erealGauge_lt C hbudget with ⟨ξ, hξpos, hξlt, hxξ⟩
    have hmem : a • x ∈ (a * ξ) • C := scale_mem_of_mem_smul hxξ
    have hle : erealGauge C (a • x) ≤ ((a * ξ : ℝ) : EReal) :=
      erealGauge_le_of_mem_smul C (by positivity) hmem
    have hltρ : ((a * ξ : ℝ) : EReal) < (ρ : EReal) := by
      have hltρ_real : a * ξ < ρ := by
        have hmul_lt : ξ * a < ρ := (lt_div_iff₀ ha).1 hξlt
        simpa [mul_comm] using hmul_lt
      exact EReal.coe_lt_coe_iff.2 hltρ_real
    exact le_of_lt (lt_of_le_of_lt hle (lt_of_lt_of_le hltρ hρ_right.le))
  · -- Conversely, a budget above `erealGauge C (a • x)` descends to a budget above `a * erealGauge C x`.
    refine le_of_forall_gt_imp_ge_of_dense ?_
    intro (r : EReal) hr
    obtain ⟨ρ, hρ_left, hρ_right⟩ := EReal.exists_between_coe_real hr
    rcases exists_mem_smul_of_erealGauge_lt C hρ_left with ⟨ξ, hξpos, hξlt, hxξ⟩
    have hxmem : x ∈ (ξ / a) • C := mem_div_smul_of_smul_mem ha hξpos hxξ
    have hle : erealGauge C x ≤ ((ξ / a : ℝ) : EReal) :=
      erealGauge_le_of_mem_smul C (div_pos hξpos ha) hxmem
    have hmul :
        (a : EReal) * erealGauge C x ≤ (a : EReal) * ((ξ / a : ℝ) : EReal) := by
      exact mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.2 ha.le)
    have hcancel : (a : EReal) * ((ξ / a : ℝ) : EReal) = (ξ : EReal) := by
      have hcancel_real : a * (ξ / a) = ξ := by
        field_simp [ha.ne']
      calc
        (a : EReal) * ((ξ / a : ℝ) : EReal) = (((a * (ξ / a)) : ℝ) : EReal) := by
          rw [EReal.coe_mul]
        _ = (ξ : EReal) := congrArg (fun z : ℝ ↦ (z : EReal)) hcancel_real
    have hlt : (a : EReal) * erealGauge C x < (ρ : EReal) := by
      exact lt_of_le_of_lt (hcancel ▸ hmul) (EReal.coe_lt_coe_iff.2 hξlt)
    exact le_of_lt (lt_of_lt_of_le hlt hρ_right.le)

/-- Scaling the argument by `λ > 0` is equivalent to replacing `C` by
`(1 / λ) • C` in the Minkowski gauge. -/
theorem erealGauge_smul_eq_inv_smul_set (C : Set H) {x : H} {a : ℝ} (ha : 0 < a) :
    erealGauge C (a • x) = erealGauge ((a⁻¹ : ℝ) • C) x := by
  -- Unfold both gauges and identify their admissible scalar sets pointwise.
  dsimp [erealGauge]
  congr 1
  ext ξ
  constructor
  · rintro ⟨r, ⟨hrpos, hrmem⟩, rfl⟩
    refine ⟨r, ?_, rfl⟩
    exact ⟨hrpos, (smul_mem_iff_mem_smul_inv_set ha hrpos).1 hrmem⟩
  · rintro ⟨r, ⟨hrpos, hrmem⟩, rfl⟩
    refine ⟨r, ?_, rfl⟩
    exact ⟨hrpos, (smul_mem_iff_mem_smul_inv_set ha hrpos).2 hrmem⟩

/-- If `C` is convex, contains `0`, and `λ` is strictly larger than the finite
value `erealGauge C x`, then `x` already belongs to `λ • C`. -/
theorem mem_smul_of_erealGauge_lt (C : Set H) (hC : Convex ℝ C) (h0C : (0 : H) ∈ C)
    {x : H} (hx : x ∈ effective_domain (erealGauge C)) {a : ℝ} (ha : erealGauge C x < (a : EReal)) :
    x ∈ a • C := by
  exact mem_smul_of_erealGauge_lt_aux C hC h0C ha

end

section

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The Minkowski gauge of `C` as a function into `]-∞,+∞]`, using nonnegativity
to exclude the value `-∞`. -/
noncomputable def minkowskiGaugeIoi (C : Set H) : H → Set.Ioi (⊥ : EReal) :=
  fun x ↦ ⟨minkowskiGauge C x, lt_of_lt_of_le (by simp) (erealGauge_nonneg C x)⟩

/-- Coercing the `]-∞,+∞]`-valued Minkowski gauge back to `EReal` recovers
the Minkowski gauge at each point. -/
@[simp] theorem minkowskiGaugeIoi_coe (C : Set H) (x : H) :
    (minkowskiGaugeIoi C x : EReal) = minkowskiGauge C x := rfl

/-- If `C` is convex and contains `0` in its interior, its extended-real Minkowski gauge
is finite everywhere and continuous on the whole space. -/
theorem minkowskiGauge_dom_eq_univ_and_continuous
    (C : Set H) (hC : Convex ℝ C) (h0C : (0 : H) ∈ interior C) :
    effective_domain (minkowskiGauge C) = Set.univ ∧ Continuous (minkowskiGauge C) := by
  have hnhds : C ∈ nhds (0 : H) := mem_interior_iff_mem_nhds.mp h0C
  have habs : Absorbent ℝ C := absorbent_nhds_zero hnhds
  have hEq : minkowskiGauge C = fun x ↦ (gauge C x : EReal) :=
    funext (minkowskiGauge_eq_coe_gauge_of_absorbent C habs)
  rw [hEq]
  constructor
  · ext x
    simp only [mem_effective_domain, Set.mem_univ, iff_true]
    exact EReal.coe_lt_top (gauge C x)
  · exact continuous_coe_real_ereal.comp (continuous_gauge hC hnhds)

end

public section

variable {q : ℕ}

/-- For a convex set `K` with `0` in its interior, the gauge of a finite nonnegative weighted
sum of vectors is bounded above by the same weighted sum of the pointwise gauges. -/
lemma gauge_le_finsupp_sum
    {K : Set (Fin q → ℝ)}
    (hK_convex : Convex ℝ K)
    (hK_zero : (0 : (Fin q → ℝ)) ∈ interior K)
    (y : (Fin q → ℝ) →₀ NNReal) :
    gauge K (y.sum (fun r a ↦ (a : ℝ) • r)) ≤
      y.sum (fun r a ↦ gauge K r * (a : ℝ)) := by
  have hK_abs : Absorbent ℝ K :=
    absorbent_nhds_zero (mem_interior_iff_mem_nhds.1 hK_zero)
  -- Rewrite the finitely supported sum as a `Finset` sum so `gauge_sum_le` applies directly.
  calc
    gauge K (y.sum (fun r a ↦ (a : ℝ) • r)) =
        gauge K (y.support.sum (fun r ↦ (y r : ℝ) • r)) := by
          rw [Finsupp.sum]
    _ ≤ y.support.sum (fun r ↦ gauge K ((y r : ℝ) • r)) :=
          gauge_sum_le (s := K) hK_convex hK_abs y.support (fun r ↦ (y r : ℝ) • r)
    _ = y.support.sum (fun r ↦ gauge K r * (y r : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro r _
          have hr_nonneg : 0 ≤ (y r : ℝ) := (y r).2
          simpa [smul_eq_mul, mul_comm] using
            (gauge_smul_of_nonneg (s := K) (a := (y r : ℝ)) hr_nonneg r)
    _ = y.sum (fun r a ↦ gauge K r * (a : ℝ)) := by
          rw [Finsupp.sum]

end
