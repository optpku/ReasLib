/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Function
public import ReasLib.Analysis.Normed.MinkowskiMetric
import ReasLib.Analysis.Convex.RelativeInterior.Continuous
import ReasLib.Analysis.Convex.RecessionCone.Bounded
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Norm gauges and Minkowski metrics

On a finite real coordinate space, norm gauges are continuous and have symmetric,
closed, bounded, convex unit balls containing the origin in their interiors. The
unit-sublevel operation is a bijection, with inverse given by the real gauge of
the ball coerced to the extended reals. Each such ball also determines a unique
Minkowski metric whose positive-radius closed balls are translates of its dilates.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Pointwise

/-- A norm gauge is continuous on `ℝ^n`. -/
theorem normGauge_continuous {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsNormGauge k) :
    Continuous k := by
  rcases hk with ⟨hk_gauge, hk_finite, _hk_even, _hk_pos⟩
  have hCsub :
      (Set.univ : Set (Fin n → ℝ)) ⊆
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) k := by
    intro x hx
    have hxlt : k x < (⊤ : EReal) := (lt_top_iff_ne_top).2 (hk_finite x)
    have hx' :
        x ∈ {x | x ∈ (Set.univ : Set (Fin n → ℝ)) ∧ k x < (⊤ : EReal)} := ⟨by simp, hxlt⟩
    simpa [effectiveDomain_eq] using hx'
  have hCrelOpen :
      euclideanRelativelyOpen n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → ℝ)) ⁻¹'
          (Set.univ : Set (Fin n → ℝ))) := by
    simpa using (euclideanRelativelyOpen_univ n)
  have hcontOn :
      ContinuousOn k (Set.univ : Set (Fin n → ℝ)) :=
    convexFunctionOn_continuousOn_of_relOpen_effectiveDomain (n := n) (f := k) hk_gauge.1
      (C := Set.univ) (hCconv := convex_univ) (hCsub := hCsub) (hCrelOpen := hCrelOpen)
  simpa using (continuousOn_univ).1 hcontOn

/-- The unit sublevel set of a norm gauge is closed. -/
theorem IsNormGauge.isClosed_unitBall {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsNormGauge k) :
    IsClosed {x : Fin n → ℝ | k x ≤ (1 : EReal)} := by
  have hcont : Continuous k := normGauge_continuous (k := k) hk
  have hclosed : IsClosed (k ⁻¹' Set.Iic (1 : EReal)) := (isClosed_Iic.preimage hcont)
  simpa [Set.preimage, Set.Iic] using hclosed

/-- The unit sublevel set of a norm gauge contains the origin in its interior. -/
theorem IsNormGauge.zero_mem_interior_unitBall {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsNormGauge k) :
    (0 : Fin n → ℝ) ∈ interior {x : Fin n → ℝ | k x ≤ (1 : EReal)} := by
  have hopen : IsOpen (k ⁻¹' Set.Iio (1 : EReal)) :=
    isOpen_Iio.preimage (normGauge_continuous hk)
  apply interior_mono (show k ⁻¹' Set.Iio (1 : EReal) ⊆ {x | k x ≤ (1 : EReal)}
    from fun x hx => show k x ≤ (1 : EReal) from (show k x < (1 : EReal) from hx).le)
  rw [hopen.interior_eq]
  change k 0 < (1 : EReal)
  rw [hk.1.2.2.2]
  exact zero_lt_one

/-- The recession cone of the unit sublevel set of a norm gauge is `{0}`. -/
theorem IsNormGauge.recessionCone_unitBall {n : ℕ}
    {k : (Fin n → ℝ) → EReal} (hk : IsNormGauge k) :
    Set.rayRecessionCone ℝ {x : Fin n → ℝ | k x ≤ (1 : EReal)} = ({0} : Set (Fin n → ℝ)) := by
  classical
  rcases hk with ⟨hk_gauge, hk_finite, _hk_even, hk_pos⟩
  rcases hk_gauge with ⟨hk_conv, hk_nonneg, hk_hom, hk0⟩
  let C : Set (Fin n → ℝ) := {x : Fin n → ℝ | k x ≤ (1 : EReal)}
  have hC0 : (0 : Fin n → ℝ) ∈ C := by
    have h0le : (0 : EReal) ≤ (1 : EReal) := by
      exact_mod_cast (show (0 : ℝ) ≤ (1 : ℝ) by norm_num)
    simp [C, hk0, h0le]
  have hsubset : Set.rayRecessionCone ℝ C ⊆ ({0} : Set (Fin n → ℝ)) := by
    intro y hy
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hypos : (0 : EReal) < k y := hk_pos y hy0
      have hy_top : k y ≠ ⊤ := hk_finite y
      have hy_bot : k y ≠ (⊥ : EReal) := IsGauge.ne_bot ⟨hk_conv, hk_nonneg, hk_hom, hk0⟩ y
      set r : ℝ := (k y).toReal
      have hrpos : 0 < r := EReal.toReal_pos hypos hy_top
      have hreq : k y = (r : EReal) := by
        simpa [r] using (EReal.coe_toReal (x := k y) hy_top hy_bot).symm
      have hmem : ((r / 2)⁻¹) • y ∈ C := by
        have hnonneg : 0 ≤ (r / 2)⁻¹ := by
          have : 0 < r / 2 := by linarith [hrpos]
          exact inv_nonneg.mpr (le_of_lt this)
        have hmem' := hy hC0 (r / 2)⁻¹ hnonneg
        simpa using hmem'
      have hle : k ((r / 2)⁻¹ • y) ≤ (1 : EReal) := by
        simpa [C] using hmem
      have hhom : k ((r / 2)⁻¹ • y) = (((r / 2)⁻¹ : ℝ) : EReal) * k y := by
        have hnonneg : 0 ≤ (r / 2)⁻¹ := by
          have : 0 < r / 2 := by linarith [hrpos]
          exact inv_nonneg.mpr (le_of_lt this)
        simpa using hk_hom y ((r / 2)⁻¹) hnonneg
      have hcalc : k ((r / 2)⁻¹ • y) = ((2 : ℝ) : EReal) := by
        have hrne : r ≠ 0 := ne_of_gt hrpos
        have hmul : ((r / 2)⁻¹ * r : ℝ) = 2 := by
          field_simp [hrne]
        calc
          k ((r / 2)⁻¹ • y) = (((r / 2)⁻¹ : ℝ) : EReal) * k y := hhom
          _ = (((r / 2)⁻¹ : ℝ) : EReal) * (r : EReal) := by
            exact congrArg (fun z => (((r / 2)⁻¹ : ℝ) : EReal) * z) hreq
          _ = ((2 : ℝ) : EReal) := by
              calc
                (((r / 2)⁻¹ : ℝ) : EReal) * (r : EReal) =
                    (((r / 2)⁻¹ * r : ℝ) : EReal) := by
                    exact (EReal.coe_mul ((r / 2)⁻¹) r).symm
                _ = ((2 : ℝ) : EReal) := by rw [hmul]
      rw [hcalc, ← EReal.coe_one, EReal.coe_le_coe_iff] at hle
      exact False.elim ((by norm_num : ¬ (2 : ℝ) ≤ 1) hle)
  have hzero : (0 : Fin n → ℝ) ∈ Set.rayRecessionCone ℝ C := by
    intro x hx t ht
    simpa using hx
  ext y
  constructor
  · intro hy
    exact hsubset hy
  · intro hy
    have : y = 0 := by simpa using hy
    subst this
    exact hzero

/-- The unit sublevel set of a norm gauge is bounded. -/
theorem IsNormGauge.isBounded_unitBall {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsNormGauge k) :
    Bornology.IsBounded {x : Fin n → ℝ | k x ≤ (1 : EReal)} := by
  classical
  let C : Set (Fin n → ℝ) := {x : Fin n → ℝ | k x ≤ (1 : EReal)}
  have hCne : C.Nonempty := IsGauge.sublevel_one_nonempty (k := k) hk.1
  have hCconv : Convex ℝ C := IsGauge.convex_sublevel_one (k := k) hk.1
  have hCclosed : IsClosed C := IsNormGauge.isClosed_unitBall (k := k) hk
  have hRec : Set.rayRecessionCone ℝ C = ({0} : Set (Fin n → ℝ)) :=
    IsNormGauge.recessionCone_unitBall (k := k) hk
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] Fin n → ℝ :=
    EuclideanSpace.equiv (Fin n) ℝ
  let C' : Set (EuclideanSpace ℝ (Fin n)) := e ⁻¹' C
  have hCne' : C'.Nonempty := by
    rcases hCne with ⟨x, hx⟩
    refine ⟨e.symm x, ?_⟩
    simpa [C', Set.preimage] using hx
  have hCclosed' : IsClosed C' := by
    simpa [C', Set.preimage] using hCclosed.preimage e.continuous
  have hCconv' : Convex ℝ C' := by
    intro x hx y hy a b ha hb hab
    have hx' : e x ∈ C := by simpa [C', Set.preimage] using hx
    have hy' : e y ∈ C := by simpa [C', Set.preimage] using hy
    have hmem : a • e x + b • e y ∈ C := hCconv hx' hy' ha hb hab
    have : e (a • x + b • y) ∈ C := by
      simpa [map_add, map_smul] using hmem
    simpa [C', Set.preimage] using this
  have hRec' : Set.rayRecessionCone ℝ C' = ({0} : Set (EuclideanSpace ℝ (Fin n))) := by
    ext y
    constructor
    · intro hy
      have hy' : e y ∈ Set.rayRecessionCone ℝ C := by
        intro x hx t ht
        have hx' : e.symm x ∈ C' := by
          simpa [C', Set.preimage] using hx
        have hmem : e.symm x + t • y ∈ C' := hy hx' t ht
        have : e (e.symm x + t • y) ∈ C := by
          simpa [C', Set.preimage] using hmem
        simpa [map_add, map_smul] using this
      have : e y ∈ ({0} : Set (Fin n → ℝ)) := by simpa [hRec] using hy'
      have hy0 : e y = 0 := by simpa using this
      have : y = 0 := by
        exact e.injective (by simpa using hy0)
      simp [this]
    · intro hy
      have hy0 : y = 0 := by simpa using hy
      subst hy0
      intro x hx t ht
      simpa using hx
  have hCbdd' : Bornology.IsBounded C' :=
    (bounded_iff_recessionCone_eq_singleton_zero
      (n := n) (C := C') hCne' hCclosed' hCconv').2 hRec'
  have hCbdd : Bornology.IsBounded (e '' C') := by
    simpa using (e.lipschitzWith.isBounded_image hCbdd')
  have hCeq : e '' C' = C := by
    simpa [C'] using (Equiv.image_preimage (e := e.toEquiv) C)
  simpa [hCeq] using hCbdd

/-- The unit sublevel set of a norm gauge is symmetric, closed, bounded, convex, and contains `0`
in its interior. -/
theorem IsNormGauge.unitBall_spec {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsNormGauge k) :
    let C := {x : Fin n → ℝ | k x ≤ (1 : EReal)};
      IsClosed C ∧
        Convex ℝ C ∧
          Bornology.IsBounded C ∧
            (0 : Fin n → ℝ) ∈ interior C ∧ (∀ x, x ∈ C → -x ∈ C) := by
  classical
  have hk' : IsNormGauge k := hk
  rcases hk with ⟨hk_gauge, _hk_finite, hk_even, _hk_pos⟩
  let C : Set (Fin n → ℝ) := {x : Fin n → ℝ | k x ≤ (1 : EReal)}
  have hCconv : Convex ℝ C := IsGauge.convex_sublevel_one (k := k) hk_gauge
  have hCclosed : IsClosed C := by
    simpa [C] using (IsNormGauge.isClosed_unitBall (k := k) hk')
  have hC0int : (0 : Fin n → ℝ) ∈ interior C := by
    simpa [C] using (IsNormGauge.zero_mem_interior_unitBall (k := k) hk')
  have hsymm : ∀ x, x ∈ C → -x ∈ C := by
    intro x hx
    simpa [C, hk_even x] using hx
  have hCbdd : Bornology.IsBounded C := by
    simpa [C] using (IsNormGauge.isBounded_unitBall (k := k) hk')
  refine ⟨hCclosed, hCconv, hCbdd, hC0int, hsymm⟩

/-- The gauge of a symmetric closed bounded convex set with `0` in its interior is a norm gauge. -/
theorem isNormGauge_coe_gauge {n : ℕ}
    {C : Set (Fin n → ℝ)} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_bdd : Bornology.IsBounded C) (hC0 : (0 : Fin n → ℝ) ∈ interior C)
    (hC_symm : ∀ x, x ∈ C → -x ∈ C) :
    IsNormGauge (fun x => (gauge C x : EReal)) := by
  have hC0mem := interior_subset hC0
  have habs : Absorbent ℝ C := absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hC0)
  have hGauge := isGauge_coe_gauge hC_closed hC_conv hC0mem
    (hC_conv.nonneg_smul_cover_of_zero_mem_interior hC0)
  refine ⟨hGauge, fun x => EReal.coe_ne_top _, ?_, ?_⟩
  · intro x
    let S : (Fin n → ℝ) → Set ℝ :=
      fun z => {r : ℝ | 0 ≤ r ∧ ∃ y ∈ C, z = r • y}
    have hS : S (-x) = S x := by
      ext r
      constructor
      · rintro ⟨hr, y, hy, hxy⟩
        exact ⟨hr, -y, hC_symm y hy, by simpa using congrArg Neg.neg hxy⟩
      · rintro ⟨hr, y, hy, hxy⟩
        exact ⟨hr, -y, hC_symm y hy, by simpa using congrArg Neg.neg hxy⟩
    change (gauge C (-x) : EReal) = (gauge C x : EReal)
    rw [gauge_eq_sInf_nonneg, gauge_eq_sInf_nonneg]
    change ((sInf (S (-x)) : ℝ) : EReal) = ((sInf (S x) : ℝ) : EReal)
    rw [hS]
  · intro x hx
    change (0 : EReal) < (gauge C x : EReal)
    exact_mod_cast ((gauge_pos habs (NormedSpace.isVonNBounded_of_isBounded ℝ hC_bdd)).2 hx)

/-- The real gauge of a symmetric closed bounded convex set containing the
origin in its interior satisfies the norm axioms. -/
theorem normAxioms_gauge {n : ℕ} {C : Set (Fin n → ℝ)}
    (hC_symm : ∀ x, x ∈ C ↔ -x ∈ C) (hC_closed : IsClosed C)
    (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    (hC0 : (0 : Fin n → ℝ) ∈ interior C) : NormAxioms (gauge C) := by
  have hk := isNormGauge_coe_gauge hC_closed hC_conv hC_bdd hC0
    (fun x hx => (hC_symm x).1 hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    exact EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero] using hk.1.2.1 x)
  · intro x
    constructor
    · intro hx
      by_contra hne
      have hpos := hk.2.2.2 x hne
      simp [hx] at hpos
    · rintro rfl
      exact gauge_zero
  · intro x y
    exact EReal.coe_le_coe_iff.mp
      (by simpa only [EReal.coe_add] using IsGauge.add_le hk.1 x y)
  · intro x r
    exact EReal.coe_injective (by simpa only [EReal.coe_mul] using IsNormGauge.smul_eq_abs hk x r)

/-- The induced norm of a Minkowski metric with prescribed balls is the gauge of `C`. -/
lemma MinkowskiMetricAxioms.normAtZero_eq_gauge {n : ℕ}
    {C : Set (Fin n → ℝ)} {ρ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ}
    (hρ : MinkowskiMetricAxioms ρ)
    (hball : ∀ ε : ℝ, 0 < ε → {y | ρ 0 y ≤ ε} = (fun c => ε • c) '' C) :
    ∀ x, normAtZero ρ x = gauge C x := by
  classical
  have hmetric := hρ.1
  have hC0 : (0 : Fin n → ℝ) ∈ C := by
    have hball1 := hball 1 (by norm_num)
    have hmem0 : (0 : Fin n → ℝ) ∈ {y | ρ 0 y ≤ (1 : ℝ)} := by
      have h0 : ρ 0 (0 : Fin n → ℝ) = 0 := hmetric.self 0
      simp [h0]
    have hmem0' : (0 : Fin n → ℝ) ∈ (fun c => (1 : ℝ) • c) '' C := by
      simpa [hball1] using hmem0
    rcases hmem0' with ⟨c, hcC, hc0⟩
    have hc0' : c = (0 : Fin n → ℝ) := by
      simpa using hc0
    simpa [hc0'] using hcC
  intro x
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ y ∈ C, x = r • y}
  have hS_bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    intro r hr
    exact hr.1
  have hS_nonempty : S.Nonempty := by
    have hnonneg : 0 ≤ ρ 0 x := hmetric.nonneg 0 x
    have hpos' : 0 < ρ 0 x + 1 := by linarith
    have hxmem : x ∈ {y | ρ 0 y ≤ ρ 0 x + 1} := by
      change ρ 0 x ≤ ρ 0 x + 1
      linarith
    have hxmem' : x ∈ (fun c => (ρ 0 x + 1) • c) '' C := by
      simpa [hball (ρ 0 x + 1) hpos'] using hxmem
    rcases hxmem' with ⟨y, hyC, hxy⟩
    refine ⟨ρ 0 x + 1, ?_, y, hyC, ?_⟩
    · linarith
    · simpa using hxy.symm
  have hle : gauge C x ≤ ρ 0 x := by
    have hnonneg : 0 ≤ ρ 0 x := hmetric.nonneg 0 x
    have hmem : ρ 0 x ∈ S := by
      by_cases hx : x = 0
      · subst hx
        refine ⟨hnonneg, 0, hC0, ?_⟩
        simp
      · have hpos' : 0 < ρ 0 x := hmetric.pos (Ne.symm hx)
        have hxmem : x ∈ {y | ρ 0 y ≤ ρ 0 x} := by
          change ρ 0 x ≤ ρ 0 x
          exact le_rfl
        have hxmem' : x ∈ (fun c => (ρ 0 x) • c) '' C := by
          simpa [hball (ρ 0 x) hpos'] using hxmem
        rcases hxmem' with ⟨y, hyC, hxy⟩
        exact ⟨hnonneg, y, hyC, by simpa using hxy.symm⟩
    have hle' : sInf S ≤ ρ 0 x := csInf_le hS_bdd hmem
    simpa only [gauge_eq_sInf_nonneg, S] using hle'
  have hge : ρ 0 x ≤ gauge C x := by
    have hbound : ∀ r ∈ S, ρ 0 x ≤ r := by
      intro r hr
      rcases hr with ⟨hr0, y, hyC, hxy⟩
      by_cases hrpos : r = 0
      · subst hrpos
        have hx0 : x = 0 := by simpa using hxy
        subst hx0
        simp [hmetric.self 0]
      · have hrpos' : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrpos)
        have hxmem : x ∈ (fun c => r • c) '' C := ⟨y, hyC, by simpa using hxy.symm⟩
        have hxmem' : x ∈ {y | ρ 0 y ≤ r} := by
          simpa [hball r hrpos'] using hxmem
        exact hxmem'
    have hge' : ρ 0 x ≤ sInf S := le_csInf hS_nonempty hbound
    simpa only [gauge_eq_sInf_nonneg, S] using hge'
  have hEq : ρ 0 x = gauge C x := le_antisymm hge hle
  calc
    normAtZero ρ x = ρ x 0 := rfl
    _ = ρ 0 x := by simpa using hmetric.comm x 0
    _ = gauge C x := hEq

/-- A symmetric closed bounded convex set containing the origin in its interior
determines a unique Minkowski metric whose closed balls are translates of its
positive dilates. -/
theorem existsUnique_minkowskiMetric_closedBall_eq_image_add_smul {n : ℕ}
    {C : Set (Fin n → ℝ)} (hC_symm : ∀ x, x ∈ C ↔ -x ∈ C) (hC_closed : IsClosed C)
    (hC_bdd : Bornology.IsBounded C) (hC_conv : Convex ℝ C)
    (hC0 : (0 : Fin n → ℝ) ∈ interior C) :
    ∃! ρ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ,
      MinkowskiMetricAxioms ρ ∧
        ∀ x : Fin n → ℝ,
          ∀ ε : ℝ, 0 < ε → {y | ρ x y ≤ ε} = (fun c => x + ε • c) '' C := by
  have hk := normAxioms_gauge hC_symm hC_closed hC_bdd hC_conv hC0
  refine ⟨normDist (gauge C), ⟨hk.minkowskiMetricAxioms, ?_⟩, ?_⟩
  · exact hk.closedBall_eq_image_add_smul (gauge_unitBall_eq hC_closed hC_conv hC0)
  · rintro ρ ⟨hρ, hball⟩
    have hball0 : ∀ ε : ℝ, 0 < ε → {y | ρ 0 y ≤ ε} = (fun c => ε • c) '' C := by
      intro ε hε
      simpa using hball 0 ε hε
    have horigin : normAtZero ρ = gauge C := funext (hρ.normAtZero_eq_gauge hball0)
    funext x y
    rw [eq_normDist_normAtZero hρ.2.1 x y, horigin]

/-- Norm gauges on a finite real coordinate space correspond bijectively to symmetric
closed bounded convex sets containing zero in their interior. The maps take the unit
sublevel set and the coerced real gauge, respectively. -/
@[expose] noncomputable def normGaugeUnitBallEquiv {n : ℕ} :
    {k : (Fin n → ℝ) → EReal // IsNormGauge k} ≃
      {C : Set (Fin n → ℝ) //
          IsClosed C ∧
            Convex ℝ C ∧
              Bornology.IsBounded C ∧
                (0 : Fin n → ℝ) ∈ interior C ∧ (∀ x, x ∈ C → -x ∈ C)} where
  toFun k := ⟨{x | k.1 x ≤ (1 : EReal)}, k.2.unitBall_spec⟩
  invFun C := ⟨fun x => (gauge C.1 x : EReal),
    isNormGauge_coe_gauge C.2.1 C.2.2.1 C.2.2.2.1 C.2.2.2.2.1 C.2.2.2.2.2⟩
  left_inv k := Subtype.ext (k.2.1.gauge_sublevel_one_eq k.2.2.1)
  right_inv C := by
    apply Subtype.ext
    exact (eq_sublevel_one_of_gauge_eq C.2.1 C.2.2.1 (interior_subset C.2.2.2.2.1)
      (C.2.2.1.nonneg_smul_cover_of_zero_mem_interior C.2.2.2.2.1) rfl).symm

/-- The forward map sends a norm gauge to its unit sublevel set. -/
theorem normGaugeUnitBallEquiv_apply {n : ℕ}
    (k : {k : (Fin n → ℝ) → EReal // IsNormGauge k}) :
    (normGaugeUnitBallEquiv k).1 = {x | k.1 x ≤ (1 : EReal)} := rfl

/-- The inverse map sends an admissible unit ball to its real gauge coerced to `EReal`. -/
theorem normGaugeUnitBallEquiv_symm_apply {n : ℕ}
    (C : {C : Set (Fin n → ℝ) // IsClosed C ∧ Convex ℝ C ∧ Bornology.IsBounded C ∧
      (0 : Fin n → ℝ) ∈ interior C ∧ (∀ x, x ∈ C → -x ∈ C)}) :
    (normGaugeUnitBallEquiv.symm C).1 = fun x => (gauge C.1 x : EReal) := rfl
