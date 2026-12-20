/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yifan Bai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Gauge
public import ReasLib.Analysis.Convex.RightScalarMultiple

/-!
# The gauge as a positively homogeneous hull

Start with the extended indicator of a nonempty convex set plus one.
Its right scalar multiple at a nonnegative scalar is the extended
indicator of the dilated set plus that scalar. If these dilates cover
the coordinate space, taking the pointwise infimum over the scalars
recovers the real Minkowski gauge, viewed as an extended-real function.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 5.
-/

public section

/-- For a nonempty convex set `C` whose nonnegative scalings cover the coordinate space,
the infimum of the nonnegative right scalar multiples of its extended indicator shifted
by one is the real gauge of `C` coerced to `EReal`. -/
lemma sInf_rightScalarMultiple_add_one_eq_coe_gauge {n : Nat} {C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C) :
    ∀ x : Fin n → ℝ,
      sInf {z : EReal | ∃ lam : ℝ, 0 ≤ lam ∧
        z = rightScalarMultiple (fun y => extendedIndicator C y + (1 : EReal)) lam x} =
        (gauge C x : EReal) := by
  intro x
  rw [sInf_rightScalarMultiple_add_one_eq_sInf_scales hCne hCconv x]
  exact sInf_nonnegScales_eq_coe_gauge hCabs x

/-- For a nonempty convex set `C` whose nonnegative scalings cover the coordinate space,
the right scalar multiple of its extended indicator shifted by one is the indicator of the
scaled set shifted by that scalar at each nonnegative scalar. The positively homogeneous
hull, given by the infimum of those multiples, is the gauge of `C`. -/
theorem gauge_indicator_add_one_hull {n : Nat} {C : Set (Fin n → ℝ)}
    (hCne : C.Nonempty) (hCconv : Convex ℝ C)
    (hCabs : ∀ x : Fin n → ℝ, ∃ lam : ℝ, 0 ≤ lam ∧ x ∈ (fun y => lam • y) '' C) :
    let h : (Fin n → ℝ) → EReal := fun x => extendedIndicator C x + (1 : EReal)
    (∀ lam : ℝ, 0 ≤ lam → ∀ x : Fin n → ℝ,
      rightScalarMultiple h lam x =
        extendedIndicator ((fun y => lam • y) '' C) x + (lam : EReal))
    ∧
    (∀ x : Fin n → ℝ,
      sInf {z : EReal | ∃ lam : ℝ, 0 ≤ lam ∧ z = rightScalarMultiple h lam x} =
        (gauge C x : EReal)) :=
  ⟨fun _ hlam x => rightScalarMultiple_extendedIndicator_add_one_nonneg hCne hCconv hlam x,
    sInf_rightScalarMultiple_add_one_eq_coe_gauge hCne hCconv hCabs⟩
