/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge.Function
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import ReasLib.Analysis.Convex.FunctionClosure
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
import ReasLib.Analysis.Convex.Polar.Bipolar
import ReasLib.Data.EReal.SMul

/-!
# Closed gauges from support functions

An extended-real gauge on a finite real coordinate space is closed when its
real-height epigraph is closed. The support function of a nonempty convex set
containing the origin is a closed gauge. Taking the support function of the polar
of a closed convex set containing the origin recovers that set as the unit sublevel,
by the bipolar theorem.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Matrix

/-- A gauge is *closed* if its epigraph over `univ` is closed. -/
@[expose] def IsClosedGauge {n : ℕ} (k : (Fin n → ℝ) → EReal) : Prop :=
  IsGauge k ∧ IsClosed (epigraph (S := (Set.univ : Set (Fin n → ℝ))) k)

/-- The support function of a nonempty convex set containing `0` is a gauge. -/
lemma SupportFunction.coordinate_isGauge_of_convex_zero_mem {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hC0 : (0 : Fin n → ℝ) ∈ C) :
    IsGauge (SupportFunction.coordinate C) := by
  obtain ⟨hclosed, _, hpos⟩ := SupportFunction.coordinate_closedProperConvex_posHom C hCne hCconv
  have hzero : SupportFunction.coordinate C 0 = 0 := by
    rw [SupportFunction.coordinate_apply]
    have himage : (fun x : Fin n → ℝ => ((dotProduct x 0 : ℝ) : EReal)) '' C =
        ({0} : Set EReal) := by
      ext z
      constructor
      · rintro ⟨x, _, rfl⟩
        simp
      · intro hz
        refine ⟨0, hC0, ?_⟩
        simpa using (Set.mem_singleton_iff.mp hz).symm
    rw [himage, sSup_singleton]
  refine ⟨hclosed.1, SupportFunction.coordinate_nonneg_of_zero_mem hC0, ?_, hzero⟩
  intro xStar r hr
  by_cases hr0 : r = 0
  · subst r
    simp [hzero]
  · simpa only [EReal.real_smul_def] using hpos xStar r (lt_of_le_of_ne hr (Ne.symm hr0))

/-- The support function of a nonempty convex set containing `0` is a closed gauge. -/
lemma SupportFunction.coordinate_isClosedGauge_of_convex_zero_mem {n : ℕ} {C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C) (hC0 : (0 : Fin n → ℝ) ∈ C) :
    IsClosedGauge (SupportFunction.coordinate C) := by
  have hclosed := (SupportFunction.coordinate_closedProperConvex_posHom C hCne hCconv).1
  exact ⟨SupportFunction.coordinate_isGauge_of_convex_zero_mem hCne hCconv hC0,
    closed_epigraph_of_closed_sublevel
      ((lowerSemicontinuous_iff_isClosed_real_sublevelSets (SupportFunction.coordinate C)).1 hclosed.2)⟩

/-- The coordinate support of the polar of a closed convex set containing zero is a closed
gauge whose unit sublevel is the original set. -/
theorem SupportFunction.coordinate_polar_closedGauge_and_unitSublevel {n : ℕ}
    {C : Set (Fin n → ℝ)} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hC0 : (0 : Fin n → ℝ) ∈ C) :
    let Cpolar : Set (Fin n → ℝ) := {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1}
    let k : (Fin n → ℝ) → EReal := SupportFunction.coordinate Cpolar
    IsClosedGauge k ∧ {x | k x ≤ (1 : EReal)} = C := by
  let Cpolar : Set (Fin n → ℝ) := {xStar | ∀ x ∈ C, (x ⬝ᵥ xStar : ℝ) ≤ 1}
  have hCpolar0 : (0 : Fin n → ℝ) ∈ Cpolar := by
    intro x hx
    simp
  have hCpolarconv : Convex ℝ Cpolar := by
    intro x hx y hy a b ha hb hab
    intro z hz
    have hle := add_le_add (mul_le_mul_of_nonneg_left (hx z hz) ha)
      (mul_le_mul_of_nonneg_left (hy z hz) hb)
    simpa [dotProduct_add, dotProduct_smul, smul_eq_mul, hab] using hle
  change IsClosedGauge (SupportFunction.coordinate Cpolar) ∧
    {x | SupportFunction.coordinate Cpolar x ≤ (1 : EReal)} = C
  refine ⟨SupportFunction.coordinate_isClosedGauge_of_convex_zero_mem
    ⟨0, hCpolar0⟩ hCpolarconv hCpolar0, ?_⟩
  rw [SupportFunction.coordinate_sublevel_one_eq_polarSet]
  exact (show {x | ∀ xStar ∈ Cpolar, (xStar ⬝ᵥ x : ℝ) ≤ 1} =
      {x | ∀ xStar ∈ Cpolar, (x ⬝ᵥ xStar : ℝ) ≤ 1} from by
    ext x
    change (∀ y ∈ Cpolar, dotProduct y x ≤ 1) ↔ (∀ y ∈ Cpolar, dotProduct x y ≤ 1)
    constructor <;> intro h y hy <;> simpa only [dotProduct_comm] using h y hy).trans
      (eq_coordinate_bipolar_of_isClosed_convex_zero_mem hCclosed hCconv hC0).symm
