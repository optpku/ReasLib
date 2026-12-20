/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Norm
public import ReasLib.Analysis.Convex.Gauge.PolarSupport
import ReasLib.Analysis.Convex.SupportFunction.Separation

/-!
# Polar norm gauges

The polar gauge of a norm gauge is the support function of its unit ball and is
itself a norm gauge. More generally, the support function of a symmetric bounded
convex set with the origin in its interior is finite, even, and strictly positive
away from the origin, so it is a norm gauge.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Matrix Pointwise

/-- The coordinate support of a nonempty symmetric bounded convex set with `0` in its
interior is a norm gauge. -/
theorem SupportFunction.isNormGauge_coordinate {n : ℕ}
    {C : Set (Fin n → ℝ)} (hCne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_bdd : Bornology.IsBounded C) (hC0 : (0 : Fin n → ℝ) ∈ interior C)
    (hC_symm : ∀ x, x ∈ C → -x ∈ C) :
    IsNormGauge (SupportFunction.coordinate C) := by
  classical
  have hCabs :
      ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C :=
    Convex.nonneg_smul_cover_of_zero_mem_interior (C := C) hC_conv hC0
  have hpol :
      polarGauge (fun x => (gauge C x : EReal)) = SupportFunction.coordinate C :=
    polarGauge.gauge_eq_coordinateSupport hCne (by
      intro x
      obtain ⟨r, hr, y, hy, hxy⟩ := hCabs x
      exact ⟨r, hr, y, hy, hxy.symm⟩)
  have hGauge : IsGauge (SupportFunction.coordinate C) := by
    simpa [hpol] using (polarGauge_isGauge (k := fun x => (gauge C x : EReal)))
  have hfinite : ∀ x, SupportFunction.coordinate C x ≠ ⊤ := by
    intro x
    exact SupportFunction.coordinate_ne_top_of_isBounded hC_bdd x
  have hsymm : ∀ x, SupportFunction.coordinate C (-x) = SupportFunction.coordinate C x := by
    intro x
    rw [SupportFunction.coordinate_apply, SupportFunction.coordinate_apply]
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, hC_symm y hy, by simp [dotProduct_neg, neg_dotProduct]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, hC_symm y hy, by simp [dotProduct_neg, neg_dotProduct]⟩
  have hpos : ∀ x, x ≠ 0 → (0 : EReal) < SupportFunction.coordinate C x := by
    exact (SupportFunction.zero_mem_interior_iff_coordinate_pos C hC_conv hCne).1 hC0
  exact ⟨hGauge, hfinite, hsymm, hpos⟩

/-- The polar gauge of a norm gauge is the support function of its unit sublevel set. -/
theorem IsNormGauge.polarGauge_eq_coordinateSupport {n : ℕ} {k : (Fin n → ℝ) → EReal}
    (hk : IsNormGauge k) :
    let C := {x : Fin n → ℝ | k x ≤ (1 : EReal)};
      polarGauge k = SupportFunction.coordinate C := by
  intro C
  have hconv : Convex ℝ C := hk.1.convex_sublevel_one
  have hcover := hconv.nonneg_smul_cover_of_zero_mem_interior hk.zero_mem_interior_unitBall
  have hpol := polarGauge.gauge_eq_coordinateSupport hk.1.sublevel_one_nonempty (by
    intro x
    obtain ⟨r, hr, y, hy, hxy⟩ := hcover x
    exact ⟨r, hr, y, hy, hxy.symm⟩)
  rw [← hk.1.gauge_sublevel_one_eq hk.2.1]
  exact hpol

/-- The polar of a norm gauge is a norm gauge. -/
theorem IsNormGauge.polarGauge {n : ℕ} {k : (Fin n → ℝ) → EReal} (hk : IsNormGauge k) :
    IsNormGauge (_root_.polarGauge k) := by
  classical
  have hC :=
    IsNormGauge.unitBall_spec (k := k) hk
  dsimp at hC
  rcases hC with ⟨_hCclosed, hCconv, hCbdd, hC0int, hCsymm⟩
  have hCne : ({x : Fin n → ℝ | k x ≤ (1 : EReal)}).Nonempty := by
    exact IsGauge.sublevel_one_nonempty (k := k) hk.1
  have hpol :
      _root_.polarGauge k = SupportFunction.coordinate {x : Fin n → ℝ | k x ≤ (1 : EReal)} :=
    (IsNormGauge.polarGauge_eq_coordinateSupport (k := k) hk)
  have hnorm :
      IsNormGauge
        (SupportFunction.coordinate {x : Fin n → ℝ | k x ≤ (1 : EReal)}) :=
    SupportFunction.isNormGauge_coordinate
      (C := {x : Fin n → ℝ | k x ≤ (1 : EReal)}) hCne hCconv hCbdd hC0int hCsymm
  simpa [hpol] using hnorm
