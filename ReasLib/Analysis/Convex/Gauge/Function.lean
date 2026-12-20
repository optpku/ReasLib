/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Cone.Basic

public import ReasLib.Analysis.Convex.Gauge.Sublevel
public import ReasLib.Analysis.Convex.Sublinear.EReal
public import ReasLib.Analysis.Convex.SublinearGauge
import ReasLib.Analysis.Convex.Sublevel
import ReasLib.Data.EReal.PositiveScaling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Gauges on finite real coordinate spaces

A gauge is a nonnegative, convex, positively homogeneous extended-real
function that vanishes at the origin. The module characterizes gauges by
their epigraphs as convex cones contained in the nonnegative-height
half-space and derives subadditivity and scaling of positive sublevels.

The unit sublevel recovers the gauge through the extended-real Minkowski
construction. For closed gauges, the unit sublevel is the unique closed
convex representative under the stated gauge hypotheses. The module also
relates finite gauges to Mathlib's real-valued set gauge.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped Pointwise

/-- A gauge on a finite real coordinate space is a convex, nonnegative extended-real
function that is homogeneous for nonnegative real scalars and vanishes at the origin.
It may take the value `⊤`. -/
@[expose] def IsGauge {n : ℕ} (k : (Fin n → ℝ) → EReal) : Prop :=
  ConvexFunctionOn (S := (Set.univ : Set (Fin n → ℝ))) k ∧
    (∀ x, 0 ≤ k x) ∧
    (∀ x (r : ℝ), 0 ≤ r → k (r • x) = (r : EReal) * k x) ∧
    k 0 = 0

/-- A function is a gauge exactly when its real-height epigraph is convex, closed under
positive dilations, contains the origin, and has only nonnegative heights. -/
theorem isGauge_iff_epigraph_cone {n : ℕ} (k : (Fin n → ℝ) → EReal) :
    IsGauge k ↔
      Convex ℝ (epigraph Set.univ k) ∧
        (∀ t : ℝ, 0 < t →
          Set.image (fun p : (Fin n → ℝ) × ℝ => t • p) (epigraph Set.univ k) ⊆
            epigraph Set.univ k) ∧
        (0, 0) ∈ epigraph Set.univ k ∧
        (∀ p ∈ epigraph Set.univ k, 0 ≤ p.2) := by
  constructor
  · intro hk
    have hpos : PositivelyHomogeneous k := by
      intro x r hr
      simpa only [EReal.real_smul_def] using hk.2.2.1 x r hr.le
    refine ⟨hk.1, epigraph_cone_of_posHom hpos, ?_, ?_⟩
    · exact mem_epigraph_univ_iff.mpr (by simp [hk.2.2.2])
    · intro p hp
      have hle := (hk.2.1 p.1).trans (mem_epigraph_univ_iff.mp hp)
      exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero] using hle)
  · rintro ⟨hconv, hcone, horigin, hheight⟩
    have hnonneg (x : Fin n → ℝ) : 0 ≤ k x := by
      by_contra! hx
      obtain ⟨r, hxr, hr⟩ := EReal.exists_between_coe_real hx
      have hr0 : 0 ≤ r := hheight (x, r) (mem_epigraph_univ_iff.mpr hxr.le)
      exact hr.not_ge (by simpa only [EReal.coe_zero] using EReal.coe_le_coe_iff.mpr hr0)
    have hk0 : k 0 = 0 := le_antisymm
      (by simpa only [EReal.coe_zero] using mem_epigraph_univ_iff.mp horigin) (hnonneg 0)
    have hpos := posHom_of_epigraph_cone hcone
    refine ⟨hconv, hnonneg, ?_, hk0⟩
    intro x r hr
    rcases hr.eq_or_lt with hr | hr
    · simp [← hr, hk0]
    · simpa only [EReal.real_smul_def] using hpos x r hr

/-- A gauge never attains `⊥` because it is nonnegative. -/
lemma IsGauge.ne_bot {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) (x : Fin n → ℝ) :
    k x ≠ (⊥ : EReal) := by
  rcases hk with ⟨_, hnonneg, _, _⟩
  intro hbot
  have h0le : (0 : EReal) ≤ k x := hnonneg x
  have h0le' : (0 : EReal) ≤ (⊥ : EReal) := by
    have h0le' := h0le
    rw [hbot] at h0le'
    exact h0le'
  have h0eq : (0 : EReal) = (⊥ : EReal) := (le_bot_iff).1 h0le'
  have h0ne : (0 : EReal) ≠ (⊥ : EReal) := by simp
  exact h0ne h0eq

/-- A gauge is subadditive. -/
lemma IsGauge.add_le {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k)
    (x y : Fin n → ℝ) : k (x + y) ≤ k x + k y := by
  have hpos : PositivelyHomogeneous k := by
    intro z r hr
    simpa only [EReal.real_smul_def] using hk.2.2.1 z r hr.le
  exact subadditive_of_convex_posHom hpos hk.1 hk.ne_bot x y

/-- The unit sublevel set of a gauge is nonempty (it contains `0`). -/
lemma IsGauge.sublevel_one_nonempty {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) :
    ({x : Fin n → ℝ | k x ≤ (1 : EReal)}).Nonempty := by
  rcases hk with ⟨_, _, _, hk0⟩
  refine ⟨0, ?_⟩
  have h0le : (0 : EReal) ≤ (1 : EReal) := by
    exact_mod_cast (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)
  simp [hk0, h0le]

/-- The unit sublevel set of a gauge is convex. -/
lemma IsGauge.convex_sublevel_one {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) :
    Convex ℝ {x : Fin n → ℝ | k x ≤ (1 : EReal)} := by
  rcases hk with ⟨hkconv, _, _, _⟩
  have hkconv' : ConvexFunction k := by
    simpa [ConvexFunction] using hkconv
  exact (convexFunction_level_sets_convex (f := k) hkconv' (1 : EReal)).2

/-- At a point where a positively homogeneous extended-real function on a real module is
nonnegative, the Minkowski gauge of its unit sublevel set equals the function's value.
This also holds when the function takes the value `⊤` at that point. -/
theorem PositivelyHomogeneous.minkowskiGauge_unit_sublevel_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E] {k : E → EReal}
    (hk : PositivelyHomogeneous k) (x : E) (hx : 0 ≤ k x) :
    minkowskiGauge {y | k y ≤ (1 : EReal)} x = k x := by
  rw [minkowskiGauge_eq_sInf]
  have admissible {t : ℝ} (ht : 0 < t) :
      x ∈ t • {y | k y ≤ (1 : EReal)} ↔ k x ≤ (t : EReal) := by
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
    change k (t⁻¹ • x) ≤ 1 ↔ k x ≤ (t : EReal)
    rw [hk x t⁻¹ (inv_pos.mpr ht), EReal.real_smul_def]
    constructor
    · intro h
      have h' := (EReal.mulPosOrderIso t ht).monotone h
      simpa only [EReal.mulPosOrderIso_apply, EReal.coe_mul_coe_inv_mul_cancel_of_pos ht,
        mul_one] using h'
    · intro h
      have h' := (EReal.mulPosOrderIso t⁻¹ (inv_pos.mpr ht)).monotone h
      simpa only [EReal.mulPosOrderIso_apply, ← EReal.coe_mul, inv_mul_cancel₀ ht.ne',
        EReal.coe_one] using h'
  refine le_antisymm ?_ (le_sInf ?_)
  · by_contra! h
    obtain ⟨t, hkt, htinf⟩ := EReal.exists_between_coe_real h
    have ht : 0 < t := EReal.coe_lt_coe_iff.mp (by simpa only [EReal.coe_zero] using hx.trans_lt hkt)
    exact htinf.not_ge (sInf_le ⟨t, ⟨ht, (admissible ht).2 hkt.le⟩, rfl⟩)
  · rintro _ ⟨t, ⟨ht, hmem⟩, rfl⟩
    exact (admissible ht).1 hmem

/-- A gauge is the extended-real Minkowski gauge of its unit sublevel set. -/
theorem IsGauge.minkowskiGauge_sublevel_one_eq {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) : minkowskiGauge {x | k x ≤ (1 : EReal)} = k := by
  have hpos : PositivelyHomogeneous k := by
    intro x r hr
    simpa only [EReal.real_smul_def] using hk.2.2.1 x r hr.le
  funext x
  exact hpos.minkowskiGauge_unit_sublevel_eq x (hk.2.1 x)

/-- Every gauge is the Minkowski gauge of a nonempty convex set, which may be taken to
be its unit sublevel set. -/
theorem IsGauge.exists_set_eq_minkowskiGauge {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) :
    ∃ C : Set (Fin n → ℝ), C.Nonempty ∧ Convex ℝ C ∧ k = minkowskiGauge C :=
  ⟨_, hk.sublevel_one_nonempty, hk.convex_sublevel_one, hk.minkowskiGauge_sublevel_one_eq.symm⟩

/-- The Minkowski gauge of a set equal to the unit sublevel set of a gauge is the gauge itself. -/
theorem minkowskiGauge_eq_of_eq_sublevel_one {n : ℕ} {k : (Fin n → ℝ) → EReal}
    {C : Set (Fin n → ℝ)} (hC : C = {x | k x ≤ (1 : EReal)}) (hk : IsGauge k) :
    minkowskiGauge C = k := by
  rw [hC, hk.minkowskiGauge_sublevel_one_eq]

/-- The gauge of the unit sublevel set of a finite-valued gauge agrees with `toReal`. -/
lemma IsGauge.gauge_sublevel_one_eq_toReal {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) (hk_finite : ∀ x, k x ≠ ⊤) :
    ∀ x, gauge {x : Fin n → ℝ | k x ≤ (1 : EReal)} x = (k x).toReal := by
  classical
  have hcoe (x : Fin n → ℝ) : ((k x).toReal : EReal) = k x :=
    EReal.coe_toReal (hk_finite x) (hk.ne_bot x)
  have hpos : (fun x => (k x).toReal).PositivelyHomogeneous := by
    intro x r hr
    change (k (r • x)).toReal = r * (k x).toReal
    apply EReal.coe_injective
    rw [EReal.coe_mul, hcoe, hcoe, hk.2.2.1 x r hr.le]
  have hsublevel : {x | (k x).toReal ≤ (1 : ℝ)} = {x | k x ≤ (1 : EReal)} := by
    ext x
    change (k x).toReal ≤ 1 ↔ k x ≤ 1
    rw [← EReal.coe_le_coe_iff, hcoe, EReal.coe_one]
  rw [← hsublevel]
  intro x
  have hnonneg : 0 ≤ (k x).toReal :=
    EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero, hcoe] using hk.2.1 x)
  exact Function.PositivelyHomogeneous.gauge_unit_sublevel_eq hpos x hnonneg

/-- The real gauge of the unit sublevel set of a finite-valued gauge agrees with that
gauge after coercion to `EReal`. -/
theorem IsGauge.gauge_sublevel_one_eq {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) (hk_finite : ∀ x, k x ≠ ⊤) :
    (fun x => (gauge {x : Fin n → ℝ | k x ≤ (1 : EReal)} x : EReal)) = k := by
  funext x
  change (gauge {y | k y ≤ (1 : EReal)} x : EReal) = k x
  rw [hk.gauge_sublevel_one_eq_toReal hk_finite x, EReal.coe_toReal (hk_finite x) (hk.ne_bot x)]

/-- A finite-valued gauge is the coerced real gauge of a nonempty convex set. -/
theorem IsGauge.exists_set_eq_gauge {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) (hk_finite : ∀ x, k x ≠ ⊤) :
    ∃ C : Set (Fin n → ℝ), C.Nonempty ∧ Convex ℝ C ∧ k = fun x => (gauge C x : EReal) :=
  ⟨_, hk.sublevel_one_nonempty, hk.convex_sublevel_one, (hk.gauge_sublevel_one_eq hk_finite).symm⟩

/-- A closed convex set containing zero whose nonnegative dilates cover the space is
the unit sublevel set of any extended-real function equal to its coerced real gauge. -/
theorem eq_sublevel_one_of_gauge_eq {n : ℕ} {k : (Fin n → ℝ) → EReal} {D : Set (Fin n → ℝ)}
    (hDclosed : IsClosed D) (hDconv : Convex ℝ D) (hD0 : (0 : Fin n → ℝ) ∈ D)
    (hDabs :
      ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' D)
    (hg : (fun x => (gauge D x : EReal)) = k) :
    D = {x | k x ≤ (1 : EReal)} := by
  have hlevel : {x | gauge D x ≤ (1 : ℝ)} = D := by
    simpa only [one_smul] using
      (closedConvexFunction_gauge_and_sublevels hDclosed hDconv hD0 hDabs).2.1 1 one_pos
  rw [← hg]
  simpa only [← EReal.coe_one, EReal.coe_le_coe_iff] using hlevel.symm

/-- For a finite-valued gauge with closed real-height epigraph and positive values
away from zero, the unit sublevel set is the unique closed convex set containing zero
whose coerced real gauge equals the function. -/
lemma sublevel_one_unique_closed_convex_of_isClosed_epigraph {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k)
    (hk_finite : ∀ x, k x ≠ ⊤)
    (hk_pos : ∀ x, x ≠ 0 → (0 : EReal) < k x)
    (hk_closed : IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k)) :
    let C : Set (Fin n → ℝ) := {x | k x ≤ (1 : EReal)}
    IsClosed C ∧
      Convex ℝ C ∧
        (0 : Fin n → ℝ) ∈ C ∧
          (fun x => (gauge C x : EReal)) = k ∧
            ∀ D : Set (Fin n → ℝ),
              IsClosed D →
                Convex ℝ D →
                  (0 : Fin n → ℝ) ∈ D →
                    (fun x => (gauge D x : EReal)) = k → D = C := by
  classical
  intro C
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [C, EReal.coe_one] using closed_sublevel_of_closed_epigraph hk_closed 1
  · have hconv : Convex ℝ {x : Fin n → ℝ | k x ≤ (1 : EReal)} :=
      IsGauge.convex_sublevel_one (k := k) hk
    simpa [C] using hconv
  · rcases hk with ⟨_, hnonneg, _, hk0⟩
    have h0le : (0 : EReal) ≤ (1 : EReal) := by
      exact_mod_cast (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)
    simp [C, hk0, h0le]
  · simpa [C] using (IsGauge.gauge_sublevel_one_eq (k := k) hk hk_finite)
  · intro D hDclosed hDconv hD0 hDg
    have hDabs :
        ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' D := by
      intro x
      by_cases hx : x = 0
      · refine ⟨0, le_rfl, ?_⟩
        refine ⟨0, hD0, ?_⟩
        simp [hx]
      · let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ y ∈ D, x = r • y}
        have hDg_x : (gauge D x : EReal) = k x := by
          simpa using congrArg (fun f => f x) hDg
        have hxpos : (0 : EReal) < (gauge D x : EReal) := by
          simpa [hDg_x] using (hk_pos x hx)
        have hxpos_real : 0 < gauge D x := (EReal.coe_pos).1 hxpos
        have hSnonempty : S.Nonempty := by
          by_contra hS
          have hSempty : S = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro r hr
            exact hS ⟨r, hr⟩
          have hx0 : gauge D x = 0 := by
            rw [gauge_eq_sInf_nonneg]
            change sInf S = 0
            rw [hSempty, Real.sInf_empty]
          simp [hx0] at hxpos_real
        rcases hSnonempty with ⟨r, hr⟩
        rcases hr with ⟨hr0, y, hyD, hxy⟩
        refine ⟨r, hr0, ?_⟩
        exact ⟨y, hyD, by simp [hxy]⟩
    have hDset :
        D = {x | k x ≤ (1 : EReal)} :=
      eq_sublevel_one_of_gauge_eq (n := n) (k := k) (D := D)
        hDclosed hDconv hD0 hDabs hDg
    simpa [C] using hDset

/-- An extended-real gauge is a norm gauge when it is finite everywhere, even,
and strictly positive away from zero. Gauge subadditivity and positive homogeneity,
together with evenness, give the usual norm laws. -/
@[expose] def IsNormGauge {n : ℕ} (k : (Fin n → ℝ) → EReal) : Prop :=
  IsGauge k ∧ (∀ x, k x ≠ ⊤) ∧ (∀ x, k (-x) = k x) ∧ (∀ x, x ≠ 0 → (0 : EReal) < k x)

/-- A norm gauge is homogeneous with factor `|r|` for every real scalar `r`. -/
lemma IsNormGauge.smul_eq_abs {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsNormGauge k)
    (x : Fin n → ℝ) (r : ℝ) :
    k (r • x) = ((|r| : ℝ) : EReal) * k x := by
  by_cases hr : 0 ≤ r
  · have hhom := hk.1.2.2.1 x r hr
    simpa [abs_of_nonneg hr] using hhom
  · have hneg : r < 0 := lt_of_not_ge hr
    have hr' : 0 ≤ -r := neg_nonneg.mpr hneg.le
    have hhom := hk.1.2.2.1 (-x) (-r) hr'
    have hsymm : k (-x) = k x := hk.2.2.1 x
    calc
      k (r • x) = k ((-r) • (-x)) := by simp
      _ = ((-r : ℝ) : EReal) * k (-x) := hhom
      _ = ((-r : ℝ) : EReal) * k x := by simp [hsymm]
      _ = ((|r| : ℝ) : EReal) * k x := by
            simp [abs_of_neg hneg]

/-- The epigraph of a gauge is a convex cone in `ℝⁿ × ℝ`. -/
@[expose] def epigraph_isConvexCone_of_isGauge {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) :
    ConvexCone ℝ ((Fin n → ℝ) × ℝ) := by
  classical
  refine
    { carrier := epigraph (S := (Set.univ : Set (Fin n → ℝ))) k
      smul_mem' := ?_
      add_mem' := ?_ }
  · intro c hc p hp
    have hc0 : 0 ≤ c := le_of_lt hc
    rcases p with ⟨x, μ⟩
    have hx : k x ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff (f := k) (x := x) (μ := μ)).1 hp
    have hhom : k (c • x) = ((c : ℝ) : EReal) * k x := hk.2.2.1 x c hc0
    have hmul :
        ((c : ℝ) : EReal) * k x ≤ ((c : ℝ) : EReal) * (μ : EReal) :=
      mul_le_mul_of_nonneg_left hx (by exact_mod_cast hc0)
    have hle : k (c • x) ≤ ((c : ℝ) : EReal) * (μ : EReal) := by
      simpa [hhom] using hmul
    have hle' : k (c • x) ≤ ((c * μ : ℝ) : EReal) := by
      simpa [EReal.coe_mul, mul_comm, mul_left_comm, mul_assoc] using hle
    simpa [mem_epigraph_univ_iff] using hle'
  · intro p hp q hq
    rcases p with ⟨x, μ⟩
    rcases q with ⟨y, ν⟩
    have hx : k x ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff (f := k) (x := x) (μ := μ)).1 hp
    have hy : k y ≤ (ν : EReal) :=
      (mem_epigraph_univ_iff (f := k) (x := y) (μ := ν)).1 hq
    have hle : k (x + y) ≤ (μ : EReal) + (ν : EReal) := by
      have hadd : k (x + y) ≤ k x + k y := IsGauge.add_le hk x y
      exact le_trans hadd (add_le_add hx hy)
    have hle' : k (x + y) ≤ ((μ + ν : ℝ) : EReal) := by
      simpa [EReal.coe_add, add_comm, add_left_comm, add_assoc] using hle
    simpa [mem_epigraph_univ_iff] using hle'

/-- The carrier of the bundled gauge cone is the real-height epigraph of the gauge. -/
theorem epigraph_isConvexCone_of_isGauge_coe {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) :
    (epigraph_isConvexCone_of_isGauge hk : Set ((Fin n → ℝ) × ℝ)) =
      epigraph (S := (Set.univ : Set (Fin n → ℝ))) k := rfl

/-- Epigraph points of a gauge have nonnegative second coordinate. -/
lemma mem_epigraph_snd_nonneg_of_isGauge {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k)
    {x : Fin n → ℝ} {r : ℝ}
    (hx : (x, r) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ))) k) : 0 ≤ r := by
  have hx' : k x ≤ (r : EReal) :=
    (mem_epigraph_univ_iff (f := k) (x := x) (μ := r)).1 hx
  have h0le : (0 : EReal) ≤ (r : EReal) := le_trans (hk.2.1 x) hx'
  exact (EReal.coe_le_coe_iff).1 h0le

/-- The coerced real gauge of a closed convex set containing zero whose nonnegative dilates
cover the space is a gauge. -/
theorem isGauge_coe_gauge {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hC0 : (0 : Fin n → ℝ) ∈ C)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C) :
    IsGauge (fun x => (gauge C x : EReal)) := by
  refine ⟨(closedConvexFunction_gauge_and_sublevels hC_closed hC_conv hC0 hCabs).1.1,
    ?_, ?_, ?_⟩
  · intro x
    change (0 : EReal) ≤ (gauge C x : EReal)
    exact_mod_cast (gauge_nonneg (s := C) x)
  · intro x r hr
    change (gauge C (r • x) : EReal) = (r : EReal) * (gauge C x : EReal)
    rw [gauge_smul_of_nonneg hr, smul_eq_mul, EReal.coe_mul]
  · simp [gauge_zero]

/-- The coerced real gauge of a closed convex set containing zero whose nonnegative dilates
cover the space has closed real-height epigraph. -/
theorem isClosed_epigraph_coe_gauge
    {n : ℕ} {C : Set (Fin n → ℝ)} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC0 : (0 : Fin n → ℝ) ∈ C)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C) :
    IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ)))
      (fun x => (gauge C x : EReal))) := by
  exact isClosed_epigraph_univ_of_lowerSemicontinuous
    (closedConvexFunction_gauge_and_sublevels hC_closed hC_conv hC0 hCabs).1.2

/-- Sublevel sets of a gauge scale by positive factors. -/
lemma sublevel_eq_smul_sublevel_one_of_isGauge {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsGauge k) {t : ℝ} (ht : 0 < t) :
    {x | k x ≤ (t : EReal)} = t • {x | k x ≤ (1 : EReal)} := by
  classical
  ext x
  constructor
  · intro hx
    refine ⟨(t⁻¹) • x, ?_, ?_⟩
    · have hhom :
        k (t⁻¹ • x) = ((t⁻¹ : ℝ) : EReal) * k x :=
        hk.2.2.1 x t⁻¹ (le_of_lt (inv_pos.mpr ht))
      have hx' : k x ≤ (t : EReal) := by simpa using hx
      have hmul :
          ((t⁻¹ : ℝ) : EReal) * k x ≤ ((t⁻¹ : ℝ) : EReal) * (t : EReal) := by
        refine mul_le_mul_of_nonneg_left hx' ?_
        exact_mod_cast (le_of_lt (inv_pos.mpr ht))
      have htne : t ≠ 0 := ne_of_gt ht
      have hmul' : ((t⁻¹ : ℝ) : EReal) * (t : EReal) = (1 : EReal) := by
        calc
          ((t⁻¹ : ℝ) : EReal) * (t : EReal) = ((t⁻¹ * t : ℝ) : EReal) := by
            simp [EReal.coe_mul]
          _ = (1 : EReal) := by
            have : (t⁻¹ * t : ℝ) = 1 := by field_simp [htne]
            simp [this]
      have hx1 : k (t⁻¹ • x) ≤ (1 : EReal) := by
        have : ((t⁻¹ : ℝ) : EReal) * k x ≤ (1 : EReal) := by
          calc
            ((t⁻¹ : ℝ) : EReal) * k x ≤ ((t⁻¹ : ℝ) : EReal) * (t : EReal) := hmul
            _ = (1 : EReal) := hmul'
        simpa [hhom] using this
      exact hx1
    · have htne : t ≠ 0 := ne_of_gt ht
      calc
        t • (t⁻¹ • x) = (t * t⁻¹) • x := by simp [smul_smul]
        _ = (1 : ℝ) • x := by simp [htne]
        _ = x := by simp
  · rintro ⟨y, hy, rfl⟩
    have hhom : k (t • y) = ((t : ℝ) : EReal) * k y :=
      hk.2.2.1 y t (le_of_lt ht)
    have hy' : k y ≤ (1 : EReal) := by simpa using hy
    have hmul :
        ((t : ℝ) : EReal) * k y ≤ ((t : ℝ) : EReal) * (1 : EReal) := by
      refine mul_le_mul_of_nonneg_left hy' ?_
      exact_mod_cast (le_of_lt ht)
    have hmul' : ((t : ℝ) : EReal) * (1 : EReal) = (t : EReal) := by
      simp
    simpa [hhom, hmul'] using hmul

/-- A gauge taking a positive finite value attains `1` on some point. -/
lemma exists_unit_level_of_pos_finite {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsGauge k) :
    (∃ y : Fin n → ℝ, (0 : EReal) < k y ∧ k y < ⊤) → ∃ y1 : Fin n → ℝ, k y1 = (1 : EReal) := by
  rintro ⟨y, hypos, hytop⟩
  have hybot : k y ≠ (⊥ : EReal) := IsGauge.ne_bot hk y
  set r : ℝ := (k y).toReal
  have hco : (r : EReal) = k y := by
    have hytop' : k y ≠ ⊤ := ne_of_lt hytop
    simpa [r] using (EReal.coe_toReal (x := k y) hytop' hybot)
  have hrpos : 0 < r := by
    have : (0 : EReal) < (r : EReal) := by simpa [hco] using hypos
    exact (EReal.coe_lt_coe_iff.mp this)
  refine ⟨(r⁻¹) • y, ?_⟩
  have hhom : k (r⁻¹ • y) = ((r⁻¹ : ℝ) : EReal) * k y :=
    hk.2.2.1 y r⁻¹ (le_of_lt (inv_pos.mpr hrpos))
  have hmul : ((r⁻¹ : ℝ) : EReal) * k y = (1 : EReal) := by
    have hrne : r ≠ 0 := ne_of_gt hrpos
    calc
      ((r⁻¹ : ℝ) : EReal) * k y = ((r⁻¹ : ℝ) : EReal) * (r : EReal) := by
        simp [hco]
      _ = ((r⁻¹ * r : ℝ) : EReal) := by
        simp [EReal.coe_mul]
      _ = (1 : EReal) := by
        have : (r⁻¹ * r : ℝ) = 1 := by field_simp [hrne]
        simp [this]
  simp [hhom, hmul]
