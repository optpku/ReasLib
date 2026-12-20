/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import ReasLib.Optimization.NetworkFlow.Antisymmetric
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

/-!
# Energy dissipation of electrical flows

Energy is half the sum of resistance times squared current over ordered
vertex pairs. Antisymmetry converts the sum of potential differences times
flow into a sum over the boundary of the network. Under the hypotheses of
Thomson's principle, the energy excess of a competing unit flow is the
energy of its difference from the Ohmic unit flow. This proves minimality
and uniqueness of the Ohmic unit flow.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open scoped BigOperators

universe u

noncomputable section

namespace ProbabilityTheory

variable {E : Type u} [Fintype E]

/-- The energy dissipation of a flow `I` with resistance function `R` is one half of the
sum of `I x y ^ 2 * R x y` over all ordered pairs of vertices. -/
@[expose]
def energyDissipation (R I : E → E → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, I x y ^ 2 * R x y

/-- The energy dissipation expands as the half-weighted double sum of the
resistance-weighted squares of the flow over all ordered pairs of vertices. -/
theorem energyDissipation_def (R I : E → E → ℝ) :
    energyDissipation R I = (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, I x y ^ 2 * R x y := rfl

open scoped Classical in
private theorem sum_union_eq_sum_diff_add_sum (A0 A1 : Set E) (f : E → ℝ) :
    let A : Set E := A0 ∪ A1
    (∑ x : A, f x) = (∑ x : ((A0 \ A1 : Set E)), f x) + ∑ x : A1, f x := by
  classical
  let A : Set E := A0 ∪ A1
  have hdisj : Disjoint (A0 \ A1 : Set E) A1 := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    exact hx0.2 hx1
  have hunion : ((A0 \ A1 : Set E) ∪ A1) = A := by
    exact Set.sdiff_union_self
  let e : ((A0 \ A1 : Set E) ⊕ A1) ≃ A :=
    (Equiv.Set.union hdisj).symm.trans <| Set.equivOfEq hunion
  calc
    ∑ x : A, f x = ∑ z : ((A0 \ A1 : Set E) ⊕ A1), f (e z) := by
      exact (Equiv.sum_comp e (fun x : A ↦ f x)).symm
    _ = (∑ x : ((A0 \ A1 : Set E)), f (e (Sum.inl x))) + ∑ x : A1, f (e (Sum.inr x)) := by
      rw [Fintype.sum_sum_type]
    _ = (∑ x : ((A0 \ A1 : Set E)), f x) + ∑ x : A1, f x := by
      simp only [e, Equiv.trans_apply, Equiv.Set.union_symm_apply_left,
        Equiv.Set.union_symm_apply_right, Set.equivOfEq_apply]

/-- For an antisymmetric flow on a finite vertex set, the ordered double sum of
potential differences times the flow equals twice the sum of the potential times
the net flow at each vertex. -/
theorem sum_potentialDiff_mul_eq_two_mul_sum_netFlowAt (I : E → E → ℝ) (w : E → ℝ)
    (hantisymm : ∀ x y : E, I x y = -I y x) :
    ∑ x : E, ∑ y : E, (w x - w y) * I x y = 2 * ∑ x : E, w x * netFlowAt I x := by
  calc
    ∑ x : E, ∑ y : E, (w x - w y) * I x y
        = ∑ x : E, ((∑ y : E, w x * I x y) - ∑ y : E, w y * I x y) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            calc
              ∑ y : E, (w x - w y) * I x y = ∑ y : E, (w x * I x y - w y * I x y) := by
                  refine Finset.sum_congr rfl fun y _ ↦ ?_
                  ring
              _ = (∑ y : E, w x * I x y) - ∑ y : E, w y * I x y := by
                  rw [Finset.sum_sub_distrib]
    _ = (∑ x : E, w x * netFlowAt I x) - ∑ x : E, ∑ y : E, w y * I x y := by
          simp only [netFlowAt, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = (∑ x : E, w x * netFlowAt I x) - ∑ y : E, w y * ∑ x : E, I x y := by
          rw [Finset.sum_comm (f := fun x y : E ↦ w y * I x y)]
          simp only [Finset.mul_sum]
    _ = (∑ x : E, w x * netFlowAt I x) - ∑ y : E, w y * (-netFlowAt I y) := by
          refine congrArg (fun t : ℝ ↦ (∑ x : E, w x * netFlowAt I x) - t) ?_
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          congr 1
          calc
            ∑ x : E, I x y = ∑ x : E, -I y x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [hantisymm x y]
            _ = -netFlowAt I y := by simp [netFlowAt]
    _ = 2 * ∑ x : E, w x * netFlowAt I x := by
          simp_rw [mul_neg]
          rw [Finset.sum_neg_distrib]
          ring

/-- Conservation of energy for a flow on the complement of `A0 ∪ A1` in a finite vertex set.
If the potential `w` is constant with value `w0` on `A0` and `w1` on `A1`, the net outward flux on `A1`
times the potential difference `w1 - w0` equals half the sum of `(w x - w y) * I x y` over all
ordered pairs of vertices. -/
theorem IsFlowOutside.potentialDiff_mul_netFlowOnSet_eq_energy
    {A0 A1 : Set E} {I : E → E → ℝ} {w : E → ℝ} {w0 w1 : ℝ}
    (hI : IsFlowOutside (A0 ∪ A1) I)
    (hw0 : Set.EqOn w (fun _ : E ↦ w0) A0)
    (hw1 : Set.EqOn w (fun _ : E ↦ w1) A1) :
    (w1 - w0) * netFlowOnSet I A1 =
      (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (w x - w y) * I x y := by
  classical
  let A : Set E := A0 ∪ A1
  let F0 : ℝ := ∑ x : ((A0 \ A1 : Set E)), netFlowAt I x
  have hA : IsFlowOutside A I := by
    simpa [A] using hI
  have hsplit_boundary : (∑ x : A, netFlowAt I x) = F0 + netFlowOnSet I A1 := by
    rw [netFlowOnSet_def]
    exact sum_union_eq_sum_diff_add_sum A0 A1 (netFlowAt I)
  have hflux_sum : F0 + netFlowOnSet I A1 = 0 := by
    rw [← hsplit_boundary]
    have hzero := hA.netFlowOnSet_eq_zero
    rw [netFlowOnSet_def] at hzero
    convert hzero using 4
  have hflux_diff : F0 = -netFlowOnSet I A1 := by
    linarith
  have hweighted_boundary :
      ∑ x : A, w x * netFlowAt I x = w0 * F0 + w1 * netFlowOnSet I A1 := by
    calc
      ∑ x : A, w x * netFlowAt I x
          = (∑ x : ((A0 \ A1 : Set E)), w x * netFlowAt I x) + ∑ x : A1, w x * netFlowAt I x :=
              sum_union_eq_sum_diff_add_sum A0 A1 (fun x ↦ w x * netFlowAt I x)
      _ = w0 * F0 + ∑ x : A1, w x * netFlowAt I x := by
            congr 1
            calc
              ∑ x : ((A0 \ A1 : Set E)), w x * netFlowAt I x
                  = ∑ x : ((A0 \ A1 : Set E)), w0 * netFlowAt I x := by
                      refine Finset.sum_congr rfl fun x _ ↦ ?_
                      have hxw : w x = w0 := hw0 x.2.1
                      rw [hxw]
              _ = w0 * F0 := by
                    simp [F0, Finset.mul_sum]
      _ = w0 * F0 + w1 * netFlowOnSet I A1 := by
            congr 1
            calc
              ∑ x : A1, w x * netFlowAt I x = ∑ x : A1, w1 * netFlowAt I x := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  have hxw : w x = w1 := hw1 x.2
                  rw [hxw]
              _ = w1 * netFlowOnSet I A1 := by
                    rw [netFlowOnSet_def, ← Finset.mul_sum]
  have hweighted_split :
      ∑ x : E, w x * netFlowAt I x =
        (∑ x : A, w x * netFlowAt I x) + ∑ x : {x : E // x ∉ A}, w x * netFlowAt I x := by
    convert (Fintype.sum_subtype_add_sum_subtype (p := fun x : E ↦ x ∈ A)
      (fun x ↦ w x * netFlowAt I x)).symm using 5
  have hweighted_total : ∑ x : E, w x * netFlowAt I x = ∑ x : A, w x * netFlowAt I x := by
    have hcompl : ∑ x : {x : E // x ∉ A}, w x * netFlowAt I x = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx0 : netFlowAt I x = 0 := hA.netFlowAt_eq_zero x.2
      simp [hx0]
    rw [hweighted_split, hcompl, add_zero]
  have hweighted : ∑ x : E, w x * netFlowAt I x = (w1 - w0) * netFlowOnSet I A1 := by
    calc
      ∑ x : E, w x * netFlowAt I x = w0 * F0 + w1 * netFlowOnSet I A1 := by
        rw [hweighted_total, hweighted_boundary]
      _ = w0 * (-netFlowOnSet I A1) + w1 * netFlowOnSet I A1 := by
            rw [hflux_diff]
      _ = (w1 - w0) * netFlowOnSet I A1 := by
            ring
  have henergy :
      ∑ x : E, ∑ y : E, (w x - w y) * I x y = 2 * ((w1 - w0) * netFlowOnSet I A1) := by
    rw [sum_potentialDiff_mul_eq_two_mul_sum_netFlowAt I w hI.antisymm, hweighted]
  have hhalf :
      (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (w x - w y) * I x y = (w1 - w0) * netFlowOnSet I A1 := by
    rw [henergy]
    ring
  exact hhalf.symm

variable {A1 A0 : Set E} {R : E → E → ℝ} {I J : E → E → ℝ}

omit [Fintype E] in
/-- An antisymmetric flow vanishes on the diagonal. -/
private theorem flow_self_eq_zero {F : E → E → ℝ}
    (hantisymm : ∀ x y : E, F x y = -F y x) (x : E) :
    F x x = 0 := by
  -- Antisymmetry at `(x, x)` forces the value to be its own negation.
  have hxx : F x x = -F x x := hantisymm x x
  linarith

/-- The difference of two unit flows is still a flow outside the
boundary set `A0 ∪ A1`. -/
private theorem sub_unitFlow_isFlowOutside
    (hI : IsUnitFlowFromTo A1 A0 I) (hJ : IsUnitFlowFromTo A1 A0 J) :
    IsFlowOutside (A0 ∪ A1) (fun x y ↦ J x y - I x y) := by
  refine ⟨?_, ?_⟩
  · -- Antisymmetry is preserved by subtraction.
    intro x y
    rw [hJ.isFlowOutside.antisymm x y, hI.isFlowOutside.antisymm x y]
    ring
  · -- Kirchhoff's rule is linear in the flow.
    intro x hx
    calc
      netFlowAt (fun x y ↦ J x y - I x y) x = netFlowAt J x - netFlowAt I x := by
        simp [netFlowAt, Finset.sum_sub_distrib]
      _ = 0 := by
        simp only [hJ.isFlowOutside.netFlowAt_eq_zero hx, hI.isFlowOutside.netFlowAt_eq_zero hx,
          sub_self]

/-- The difference of two unit flows has zero total flux through
`A1`. -/
private theorem sub_unitFlow_netFlowOnSet_eq_zero
    (hI : IsUnitFlowFromTo A1 A0 I) (hJ : IsUnitFlowFromTo A1 A0 J) :
    netFlowOnSet (fun x y ↦ J x y - I x y) A1 = 0 := by
  classical
  -- The boundary flux is linear, and both unit flows carry flux `1` through `A1`.
  calc
    netFlowOnSet (fun x y ↦ J x y - I x y) A1 = netFlowOnSet J A1 - netFlowOnSet I A1 := by
      simp [netFlowOnSet, netFlowAt, Finset.sum_sub_distrib]
    _ = 1 - 1 := by rw [hJ.netFlowOnSet_eq_one, hI.netFlowOnSet_eq_one]
    _ = 0 := by ring

/-- The mixed potential term attached to the difference of two unit
flows vanishes. -/
private theorem sub_unitFlow_mixed_term_eq_zero
    (hI : IsUnitFlowFromTo A1 A0 I) (hJ : IsUnitFlowFromTo A1 A0 J)
    {u : E → ℝ} {u0 u1 : ℝ}
    (hu0 : Set.EqOn u (fun _ : E ↦ u0) A0)
    (hu1 : Set.EqOn u (fun _ : E ↦ u1) A1) :
    ∑ x : E, ∑ y : E, (u x - u y) * (J x y - I x y) = 0 := by
  -- The boundary conservation identity expresses the mixed sum in terms of net flux.
  have hhalf :
      (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (u x - u y) * (J x y - I x y) = 0 := by
    simpa [sub_unitFlow_netFlowOnSet_eq_zero (hI := hI) (hJ := hJ)] using
      (IsFlowOutside.potentialDiff_mul_netFlowOnSet_eq_energy
        (A0 := A0) (A1 := A1)
        (I := fun x y ↦ J x y - I x y)
        (w := u) (w0 := u0) (w1 := u1)
        (sub_unitFlow_isFlowOutside (hI := hI) (hJ := hJ)) hu0 hu1).symm
  -- Clearing the harmless factor `1 / 2` gives the desired vanishing.
  nlinarith

omit [Fintype E] in
/-- Pointwise expansion of the quadratic energy term around the
difference `J - I`. -/
private theorem energySubExpansionSummand (R I J : E → E → ℝ) (x y : E) :
    J x y ^ 2 * R x y = I x y ^ 2 * R x y + (J x y - I x y) ^ 2 * R x y +
      2 * (I x y * (J x y - I x y) * R x y) := by
  -- Rewrite `J x y` as `I x y + (J x y - I x y)` and expand the square.
  have hsplit : J x y = I x y + (J x y - I x y) := by ring
  rw [hsplit]
  ring

/-- The current-flow cross term is the potential-difference term. -/
private theorem currentCrossTerm_eq_potentialTerm
    (hR : ∀ ⦃x y : E⦄, x ≠ y → 0 < R x y)
    (hI : IsUnitFlowFromTo A1 A0 I)
    {u : E → ℝ}
    (hOhm : ∀ ⦃x y : E⦄, x ≠ y → I x y = (u x - u y) / R x y)
    (K : E → E → ℝ) (x y : E) :
    I x y * K x y * R x y = (u x - u y) * K x y := by
  -- Off the diagonal this is just Ohm's law; on the diagonal `I x x = 0`.
  by_cases hxy : x = y
  · subst y
    have hdiag : I x x = 0 := flow_self_eq_zero hI.isFlowOutside.antisymm x
    simp [hdiag]
  · have hOhmxy : I x y = (u x - u y) / R x y := hOhm hxy
    have hRne : R x y ≠ 0 := ne_of_gt (hR hxy)
    have hcancel : ((u x - u y) / R x y) * R x y = u x - u y :=
      div_mul_cancel₀ _ hRne
    calc
      I x y * K x y * R x y = ((u x - u y) / R x y) * K x y * R x y := by
        conv_lhs => rw [hOhmxy]
      _ = (((u x - u y) / R x y) * R x y) * K x y := by ring
      _ = (u x - u y) * K x y := by rw [hcancel]

/-- The factor `(1 / 2)` cancels the doubled double sum. -/
private theorem half_double_sum_eq_sum (f : E → E → ℝ) :
    (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, 2 * f x y = ∑ x : E, ∑ y : E, f x y := by
  -- Expanding `2 * f x y` as `f x y + f x y` leaves one copy after multiplying by `1 / 2`.
  simp_rw [two_mul, Finset.sum_add_distrib]
  ring

/-- Expanding the energy of `J` around the current flow `I` isolates
the quadratic error term and the mixed potential term. -/
private theorem energyDissipation_sub_decomposition
    (hR : ∀ ⦃x y : E⦄, x ≠ y → 0 < R x y)
    (hI : IsUnitFlowFromTo A1 A0 I)
    {u : E → ℝ}
    (hOhm : ∀ ⦃x y : E⦄, x ≠ y → I x y = (u x - u y) / R x y)
    (J : E → E → ℝ) :
    energyDissipation R J = energyDissipation R I + energyDissipation R (fun x y ↦ J x y - I x y) +
      ∑ x : E, ∑ y : E, (u x - u y) * (J x y - I x y) := by
  have hexpand :
      ∑ x : E, ∑ y : E, J x y ^ 2 * R x y =
        ∑ x : E, ∑ y : E,
          ((I x y) ^ 2 * R x y + (J x y - I x y) ^ 2 * R x y +
            2 * (I x y * (J x y - I x y) * R x y)) := by
    -- Expand the quadratic term pointwise and then sum the identity.
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact energySubExpansionSummand R I J x y
  have hcross :
      ∑ x : E, ∑ y : E, I x y * (J x y - I x y) * R x y =
        ∑ x : E, ∑ y : E, (u x - u y) * (J x y - I x y) := by
    -- Rewrite the cross term pointwise by Ohm's law away from the diagonal.
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact currentCrossTerm_eq_potentialTerm
      (hR := hR) (hI := hI) (hOhm := hOhm) (fun x y ↦ J x y - I x y) x y
  -- Expand `(I + (J - I))^2` pointwise and then rewrite the cross term via `hcross`.
  calc
    energyDissipation R J
        = (1 / 2 : ℝ) * ∑ x : E, ∑ y : E,
            ((I x y) ^ 2 * R x y + (J x y - I x y) ^ 2 * R x y +
              2 * (I x y * (J x y - I x y) * R x y)) := by
          rw [energyDissipation_def, hexpand]
    _ = (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (I x y) ^ 2 * R x y
          + (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (J x y - I x y) ^ 2 * R x y
          + (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, 2 * (I x y * (J x y - I x y) * R x y) := by
            simp_rw [Finset.sum_add_distrib]
            ring
    _ = (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (I x y) ^ 2 * R x y
          + (1 / 2 : ℝ) * ∑ x : E, ∑ y : E, (J x y - I x y) ^ 2 * R x y
          + ∑ x : E, ∑ y : E, I x y * (J x y - I x y) * R x y := by
            rw [half_double_sum_eq_sum (fun x y ↦ I x y * (J x y - I x y) * R x y)]
    _ = energyDissipation R I + energyDissipation R (fun x y ↦ J x y - I x y) +
          ∑ x : E, ∑ y : E, I x y * (J x y - I x y) * R x y := by
            rw [energyDissipation_def, energyDissipation_def]
    _ = energyDissipation R I + energyDissipation R (fun x y ↦ J x y - I x y) +
          ∑ x : E, ∑ y : E, (u x - u y) * (J x y - I x y) := by
            rw [hcross]

/-- A flow outside `A` has nonnegative energy dissipation when the resistance is positive
on distinct vertices. Antisymmetry forces the diagonal contribution to vanish. -/
theorem IsFlowOutside.energyDissipation_nonneg
    {A : Set E} {F : E → E → ℝ}
    (hR : ∀ ⦃x y : E⦄, x ≠ y → 0 < R x y)
    (hF : IsFlowOutside A F) :
    0 ≤ energyDissipation R F := by
  -- Each summand is nonnegative, so the whole energy is nonnegative.
  rw [energyDissipation_def]
  have hsum_nonneg : 0 ≤ ∑ x : E, ∑ y : E, F x y ^ 2 * R x y := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    refine Finset.sum_nonneg fun y _ ↦ ?_
    by_cases hxy : x = y
    · subst y
      have hdiag : F x x = 0 := flow_self_eq_zero hF.antisymm x
      simp [hdiag]
    · exact mul_nonneg (sq_nonneg _) (le_of_lt (hR hxy))
  nlinarith

/-- A flow outside `A` with zero energy dissipation vanishes when the resistance is positive
on distinct vertices. -/
theorem IsFlowOutside.eq_zero_of_energyDissipation_eq_zero
    {A : Set E} {D : E → E → ℝ}
    (hR : ∀ ⦃x y : E⦄, x ≠ y → 0 < R x y)
    (hD : IsFlowOutside A D)
    (hEnergy : energyDissipation R D = 0) :
    D = 0 := by
  classical
  have hterm_nonneg : ∀ x y : E, 0 ≤ D x y ^ 2 * R x y := by
    intro x y
    by_cases hxy : x = y
    · subst y
      have hdiag : D x x = 0 := flow_self_eq_zero hD.antisymm x
      simp [hdiag]
    · exact mul_nonneg (sq_nonneg _) (le_of_lt (hR hxy))
  have hsum_nonneg : 0 ≤ ∑ x : E, ∑ y : E, D x y ^ 2 * R x y := by
    refine Finset.sum_nonneg fun x _ ↦ ?_
    exact Finset.sum_nonneg fun y _ ↦ hterm_nonneg x y
  -- Zero energy forces the whole quadratic sum to vanish.
  have hsum_zero : ∑ x : E, ∑ y : E, D x y ^ 2 * R x y = 0 := by
    rw [energyDissipation_def] at hEnergy
    nlinarith
  -- A nonzero coefficient would contribute a strictly positive summand.
  -- That is impossible when the total quadratic sum is zero.
  by_contra hDzero
  have hexists : ∃ x y : E, D x y ≠ 0 := by
    by_contra hnone
    apply hDzero
    funext x y
    by_contra hxy
    exact hnone ⟨x, y, hxy⟩
  rcases hexists with ⟨x, y, hxy0⟩
  have hxy : x ≠ y := by
    intro hxy_eq
    subst y
    exact hxy0 (flow_self_eq_zero hD.antisymm x)
  have hterm_pos : 0 < D x y ^ 2 * R x y := by
    exact mul_pos (sq_pos_of_ne_zero hxy0) (hR hxy)
  have hinner_le :
      D x y ^ 2 * R x y ≤ ∑ y' : E, D x y' ^ 2 * R x y' := by
    simpa using
      (Finset.single_le_sum (fun y' _ ↦ hterm_nonneg x y') (Finset.mem_univ y))
  have houter_le :
      ∑ y' : E, D x y' ^ 2 * R x y' ≤ ∑ x' : E, ∑ y' : E, D x' y' ^ 2 * R x' y' := by
    simpa using
      (Finset.single_le_sum
        (fun x' _ ↦ Finset.sum_nonneg fun y' _ ↦ hterm_nonneg x' y')
        (Finset.mem_univ x))
  have hsum_pos : 0 < ∑ x' : E, ∑ y' : E, D x' y' ^ 2 * R x' y' :=
    lt_of_lt_of_le hterm_pos (le_trans hinner_le houter_le)
  linarith

/-- With positive resistance on distinct vertices, the excess energy of a competing unit flow
`J` over a unit flow `I` satisfying Ohm's law with a boundary-constant potential is the energy
of the difference flow `J - I`. -/
theorem IsUnitFlowFromTo.energyDissipation_gap
    (hR : ∀ ⦃x y : E⦄, x ≠ y → 0 < R x y)
    (hI : IsUnitFlowFromTo A1 A0 I)
    {u : E → ℝ}
    (hOhm : ∀ ⦃x y : E⦄, x ≠ y → I x y = (u x - u y) / R x y)
    {u0 u1 : ℝ}
    (hu0 : Set.EqOn u (fun _ : E ↦ u0) A0)
    (hu1 : Set.EqOn u (fun _ : E ↦ u1) A1)
    (hJ : IsUnitFlowFromTo A1 A0 J) :
    energyDissipation R J = energyDissipation R I + energyDissipation R (fun x y ↦ J x y - I x y) := by
  have hdecomp := energyDissipation_sub_decomposition hR hI hOhm J
  have hmixed := sub_unitFlow_mixed_term_eq_zero hI hJ hu0 hu1
  rw [hmixed, add_zero] at hdecomp
  exact hdecomp

/-- Thomson's variational principle. Among unit flows from `A1` to `A0`, a unit flow generated
by a boundary-constant Ohm-law potential minimizes energy dissipation when resistance is
positive on distinct vertices. -/
theorem IsUnitFlowFromTo.energyDissipation_le
    (hR : ∀ ⦃x y : E⦄, x ≠ y → 0 < R x y)
    (hI : IsUnitFlowFromTo A1 A0 I)
    {u : E → ℝ}
    (hOhm : ∀ ⦃x y : E⦄, x ≠ y → I x y = (u x - u y) / R x y)
    {u0 u1 : ℝ}
    (hu0 : Set.EqOn u (fun _ : E ↦ u0) A0)
    (hu1 : Set.EqOn u (fun _ : E ↦ u1) A1)
    (hJ : IsUnitFlowFromTo A1 A0 J) :
    energyDissipation R I ≤ energyDissipation R J := by
  rw [IsUnitFlowFromTo.energyDissipation_gap hR hI hOhm hu0 hu1 hJ]
  have hdiff_nonneg := IsFlowOutside.energyDissipation_nonneg hR (sub_unitFlow_isFlowOutside hI hJ)
  linarith only [hdiff_nonneg]

/-- With positive resistance on distinct vertices, a competitor has the same energy dissipation
as a unit flow generated by a boundary-constant Ohm-law potential exactly when the flows agree. -/
theorem IsUnitFlowFromTo.energyDissipation_eq_iff
    (hR : ∀ ⦃x y : E⦄, x ≠ y → 0 < R x y)
    (hI : IsUnitFlowFromTo A1 A0 I)
    {u : E → ℝ}
    (hOhm : ∀ ⦃x y : E⦄, x ≠ y → I x y = (u x - u y) / R x y)
    {u0 u1 : ℝ}
    (hu0 : Set.EqOn u (fun _ : E ↦ u0) A0)
    (hu1 : Set.EqOn u (fun _ : E ↦ u1) A1)
    (hJ : IsUnitFlowFromTo A1 A0 J) :
    energyDissipation R I = energyDissipation R J ↔ I = J := by
  constructor
  · intro hEq
    have hgap := IsUnitFlowFromTo.energyDissipation_gap hR hI hOhm hu0 hu1 hJ
    -- Equality of energies forces the quadratic error term to vanish.
    have hdiff_zero : energyDissipation R (fun x y ↦ J x y - I x y) = 0 := by
      linarith only [hEq, hgap]
    have hzero : (fun x y ↦ J x y - I x y) = 0 :=
      IsFlowOutside.eq_zero_of_energyDissipation_eq_zero hR
        (sub_unitFlow_isFlowOutside hI hJ) hdiff_zero
    -- A vanishing difference flow means that `I` and `J` agree pointwise.
    funext x y
    have hxy : J x y - I x y = 0 := congrFun (congrFun hzero x) y
    exact (sub_eq_zero.mp hxy).symm
  · intro hIJ
    subst J
    rfl

/-- Two unit flows between the same boundary sets that each satisfy Ohm's law with a
boundary-constant potential coincide when resistance is positive on distinct vertices. -/
theorem IsUnitFlowFromTo.eq_of_boundary_ohmic
    (hR : ∀ ⦃x y : E⦄, x ≠ y → 0 < R x y)
    (hI : IsUnitFlowFromTo A1 A0 I)
    {u : E → ℝ}
    (hOhmI : ∀ ⦃x y : E⦄, x ≠ y → I x y = (u x - u y) / R x y)
    {u0 u1 : ℝ}
    (hu0 : Set.EqOn u (fun _ : E ↦ u0) A0)
    (hu1 : Set.EqOn u (fun _ : E ↦ u1) A1)
    (hJ : IsUnitFlowFromTo A1 A0 J)
    {v : E → ℝ}
    (hOhmJ : ∀ ⦃x y : E⦄, x ≠ y → J x y = (v x - v y) / R x y)
    {v0 v1 : ℝ}
    (hv0 : Set.EqOn v (fun _ : E ↦ v0) A0)
    (hv1 : Set.EqOn v (fun _ : E ↦ v1) A1) :
    I = J := by
  -- Each current flow minimizes the same energy, so the two energies must coincide.
  have hIJ : energyDissipation R I ≤ energyDissipation R J :=
    IsUnitFlowFromTo.energyDissipation_le
      (hR := hR) (hI := hI) (hOhm := hOhmI) (hu0 := hu0) (hu1 := hu1) (hJ := hJ)
  have hJI : energyDissipation R J ≤ energyDissipation R I :=
    IsUnitFlowFromTo.energyDissipation_le
      (hR := hR) (hI := hJ) (hOhm := hOhmJ) (hu0 := hv0) (hu1 := hv1) (hJ := hI)
  have hEq : energyDissipation R I = energyDissipation R J := le_antisymm hIJ hJI
  -- Equality in the minimizing principle identifies the two flows.
  exact (IsUnitFlowFromTo.energyDissipation_eq_iff
    (hR := hR) (hI := hI) (hOhm := hOhmI) (hu0 := hu0) (hu1 := hu1) (hJ := hJ)).mp hEq

end ProbabilityTheory
