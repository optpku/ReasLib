/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Convex.StdSimplexMax
public import ReasLib.Analysis.Normed.Lp.QuadraticConjugate
import ReasLib.Algebra.Order.Ring.Quadratic
import ReasLib.Analysis.Normed.Lp.Dual
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# An ℓ¹-quadratic proximal value on the simplex

The proximal value minimizes a linear displacement plus a squared
`ℓ¹` displacement penalty over the standard simplex. When the base point
is feasible, the linear coefficients can be shifted by a common constant
without changing the value. For positive penalty scale, a dual formulation
uses a squared supremum-norm penalty. After normalizing the smallest linear
coefficient to zero, the negative proximal value is the attained minimum
of a scalar objective involving positive parts over nonnegative thresholds.

## References

* Yurii Nesterov, *Smooth Minimization of Non-smooth Functions*, Section 5.
-/

@[expose] public section

open scoped BigOperators

namespace Optimization

/-- The ℓ¹-quadratic proximal value on the standard simplex is the infimum of the linear
displacement from `xbar` with coefficients `gbar`, plus half of `L` times the squared ℓ¹
displacement. It is defined for every real scale `L` and every base point `xbar`. -/
noncomputable def simplexL1ProxValue (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ) : ℝ :=
  sInf
    ((fun x =>
        (∑ i, gbar i * (x i - xbar i)) +
          (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ)) '' standardSimplex ℝ (Fin n))

/-- If the base point `xbar` is feasible, the ℓ¹-quadratic proximal objective attains its
least value on the standard simplex for any real scale `L`. -/
theorem simplexL1ProxValue_isLeast (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hxbar : xbar ∈ standardSimplex ℝ (Fin n)) :
    IsLeast
      ((fun x => (∑ i, gbar i * (x i - xbar i)) +
        (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ)) '' standardSimplex ℝ (Fin n))
      (simplexL1ProxValue n xbar gbar L) := by
  let f : (Fin n → ℝ) → ℝ := fun x =>
    (∑ i, gbar i * (x i - xbar i)) + (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ)
  have hlin : Continuous (fun x : Fin n → ℝ => ∑ i, gbar i * (x i - xbar i)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).sub continuous_const)
  have habs : Continuous (fun x : Fin n → ℝ => ∑ i, |x i - xbar i|) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).abs
  have hf : Continuous f := hlin.add (continuous_const.mul (habs.pow 2))
  obtain ⟨m, hm⟩ :=
    ((isCompact_standardSimplex ℝ (Fin n)).image hf).exists_isLeast
      (Set.Nonempty.image f ⟨xbar, hxbar⟩)
  change IsLeast (f '' standardSimplex ℝ (Fin n)) (sInf (f '' standardSimplex ℝ (Fin n)))
  rw [hm.csInf_eq]
  exact hm

/-- The coordinate sum of the difference of two simplex points is zero. -/
private lemma sum_sub_eq_zero_of_mem_stdSimplex {n : ℕ} {x xbar : Fin n → ℝ}
    (hx : x ∈ standardSimplex ℝ (Fin n)) (hxbar : xbar ∈ standardSimplex ℝ (Fin n)) :
    (∑ i, (x i - xbar i)) = 0 := by
  rw [Finset.sum_sub_distrib, hx.2, hxbar.2, sub_self]

/-- At a feasible base point `xbar`, adding a constant to every coefficient of `gbar`
leaves the simplex proximal value unchanged for any real scale `L`. -/
lemma simplexL1ProxValue_add_const (n : ℕ) (xbar gbar : Fin n → ℝ) (L c : ℝ)
    (hxbar : xbar ∈ standardSimplex ℝ (Fin n)) :
    simplexL1ProxValue n xbar (fun i => gbar i + c) L =
      simplexL1ProxValue n xbar gbar L := by
  classical
  let Φ : (Fin n → ℝ) → ℝ := fun x =>
    (∑ i, gbar i * (x i - xbar i)) +
      (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ)
  let Φ' : (Fin n → ℝ) → ℝ := fun x =>
    (∑ i, (gbar i + c) * (x i - xbar i)) +
      (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ)
  have hpoint : ∀ x ∈ standardSimplex ℝ (Fin n), Φ' x = Φ x := by
    intro x hx
    have hsum : ∑ i, (x i - xbar i) = 0 :=
      sum_sub_eq_zero_of_mem_stdSimplex (hx := hx) (hxbar := hxbar)
    have hlin :
        ∑ i, (gbar i + c) * (x i - xbar i) = ∑ i, gbar i * (x i - xbar i) := by
      calc
        ∑ i, (gbar i + c) * (x i - xbar i)
            = ∑ i, (gbar i * (x i - xbar i) + c * (x i - xbar i)) := by
                simp [add_mul]
        _ = (∑ i, gbar i * (x i - xbar i)) + (∑ i, c * (x i - xbar i)) := by
              simpa using
                (Finset.sum_add_distrib (s := Finset.univ)
                  (f := fun i => gbar i * (x i - xbar i))
                  (g := fun i => c * (x i - xbar i)))
        _ = (∑ i, gbar i * (x i - xbar i)) + c * (∑ i, (x i - xbar i)) := by
              have hsumc :
                  ∑ i, c * (x i - xbar i) = c * ∑ i, (x i - xbar i) := by
                symm
                simpa using (Finset.mul_sum (a := c) (s := Finset.univ)
                  (f := fun i => x i - xbar i))
              simp [hsumc]
        _ = ∑ i, gbar i * (x i - xbar i) := by
              simp [hsum]
    simp [Φ', Φ, hlin]
  have himage : Φ' '' standardSimplex ℝ (Fin n) = Φ '' standardSimplex ℝ (Fin n) := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hpoint x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hpoint x hx⟩
  have hsInf : sInf (Φ' '' standardSimplex ℝ (Fin n)) = sInf (Φ '' standardSimplex ℝ (Fin n)) := by
    simp [himage]
  simpa [simplexL1ProxValue, Φ, Φ'] using hsInf

/-- Shifting by the minimum coordinate makes the infimum zero for a finite index set. -/
private lemma sInf_sub_min_eq_zero (n : ℕ) (gbar : Fin n → ℝ) (hn : 0 < n) :
    let α := sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n)))
    sInf ((fun i => gbar i - α) '' (Set.univ : Set (Fin n))) = 0 := by
  classical
  intro α
  have hbdd : BddBelow ((fun i => gbar i) '' (Set.univ : Set (Fin n))) := by
    have hfin : ((fun i => gbar i) '' (Set.univ : Set (Fin n))).Finite :=
      (Set.finite_univ.image fun i => gbar i)
    exact hfin.bddBelow
  have hne : ((fun i => gbar i) '' (Set.univ : Set (Fin n))).Nonempty := by
    refine ⟨gbar ⟨0, hn⟩, ?_⟩
    exact ⟨⟨0, hn⟩, by simp, rfl⟩
  have hset :
      ((fun i => gbar i - α) '' (Set.univ : Set (Fin n))) =
        (fun x => -α + x) '' ((fun i => gbar i) '' (Set.univ : Set (Fin n))) := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨gbar i, ?_, ?_⟩
      · exact ⟨i, hi, rfl⟩
      · ring
    · rintro ⟨x, hx, rfl⟩
      rcases hx with ⟨i, hi, rfl⟩
      exact ⟨i, hi, by ring⟩
  have hshift :
      sInf ((fun x => -α + x) '' ((fun i => gbar i) '' (Set.univ : Set (Fin n)))) =
        -α + sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) :=
    ((OrderIso.addLeft (-α)).map_csInf' hne hbdd).symm
  calc
    sInf ((fun i => gbar i - α) '' (Set.univ : Set (Fin n)))
        =
        sInf ((fun x => -α + x) '' ((fun i => gbar i) '' (Set.univ : Set (Fin n)))) := by
          rw [hset]
    _ = -α + sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) := hshift
    _ = 0 := by simp [α]

/-- Subtracting the minimum coordinate from the coefficients normalizes their minimum
to zero while preserving the ℓ¹-quadratic proximal value at a feasible base point
for any real scale `L`. -/
theorem simplexL1ProxValue_exists_min_zero (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hxbar : xbar ∈ standardSimplex ℝ (Fin n)) :
    ∃ gbar' : Fin n → ℝ,
      sInf ((fun i => gbar' i) '' (Set.univ : Set (Fin n))) = 0 ∧
        simplexL1ProxValue n xbar gbar' L = simplexL1ProxValue n xbar gbar L := by
  classical
  by_cases hzero : n = 0
  · subst hzero
    exfalso
    rw [standardSimplex_of_isEmpty_index] at hxbar
    exact hxbar
  · have hn : 0 < n := Nat.pos_of_ne_zero hzero
    let α : ℝ := sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n)))
    let gbar' : Fin n → ℝ := fun i => gbar i - α
    refine ⟨gbar', ?_, ?_⟩
    · simpa [gbar', α] using
        (sInf_sub_min_eq_zero (n := n) (gbar := gbar) hn)
    · simpa [gbar', sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
        (simplexL1ProxValue_add_const (n := n) (xbar := xbar) (gbar := gbar)
          (L := L) (c := -α) (hxbar := hxbar))

/-- The simplex ℓ¹ minimax payoff pairs the shifted coefficients `gbar + s` with
the displacement `x - xbar` and subtracts the squared supremum norm of `s` scaled
by `1 / (2 * L)`. -/
noncomputable def simplexL1Payoff {n : ℕ} (L : ℝ) (xbar gbar x s : Fin n → ℝ) : ℝ :=
  (∑ i, (gbar i + s i) * (x i - xbar i)) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)

/-- For positive `L`, the ℓ¹-quadratic proximal value is the infimum over the simplex
of the pointwise supremum of the shifted dual payoff. -/
lemma simplexL1ProxValue_eq_inf_sup (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ) (hL : 0 < L) :
    simplexL1ProxValue n xbar gbar L =
      sInf
        ((fun x =>
            sSup
              ((fun s : Fin n → ℝ =>
                    simplexL1Payoff L xbar gbar x s) ''
                (Set.univ : Set (Fin n → ℝ)))) '' standardSimplex ℝ (Fin n)) := by
  classical
  let Φ : (Fin n → ℝ) → ℝ := fun x =>
    (∑ i, gbar i * (x i - xbar i)) +
      (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ)
  let Φ' : (Fin n → ℝ) → ℝ := fun x =>
    sSup
      ((fun s : Fin n → ℝ =>
            simplexL1Payoff L xbar gbar x s) '' (Set.univ : Set (Fin n → ℝ)))
  have hpoint : ∀ x, Φ x = Φ' x := by
    intro x
    have h :=
      ReasLib.l1Quadratic_eq_sSup_linf (g := gbar) (h := fun i => x i - xbar i)
        (L := L) hL
    simpa [Φ, Φ', simplexL1Payoff] using h
  have himage : Φ '' standardSimplex ℝ (Fin n) = Φ' '' standardSimplex ℝ (Fin n) := by
    ext r
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hpoint x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hpoint x⟩
  change sInf (Φ '' standardSimplex ℝ (Fin n)) = sInf (Φ' '' standardSimplex ℝ (Fin n))
  rw [himage]

/-- For a nonempty simplex and positive `L`, the supremum of the pointwise infima
of the ℓ¹ minimax payoff is at most the infimum of the pointwise suprema. -/
lemma simplexL1Payoff_sup_inf_le_inf_sup (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hn : 0 < n) (hL : 0 < L) :
    sSup
        ((fun s : Fin n → ℝ =>
              sInf
                ((fun x : Fin n → ℝ =>
                      simplexL1Payoff L xbar gbar x s) '' standardSimplex ℝ (Fin n))) ''
          (Set.univ : Set (Fin n → ℝ))) ≤
      sInf
        ((fun x =>
              sSup
                ((fun s : Fin n → ℝ =>
                      simplexL1Payoff L xbar gbar x s) ''
                  (Set.univ : Set (Fin n → ℝ)))) '' standardSimplex ℝ (Fin n)) := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  have hne_simplex : (standardSimplex ℝ (Fin n)).Nonempty :=
    ⟨Pi.single i₀ 1, single_mem_standardSimplex ℝ i₀⟩
  have hne_sup :
      ((fun s : Fin n → ℝ =>
            sInf
              ((fun x : Fin n → ℝ =>
                    simplexL1Payoff L xbar gbar x s) '' standardSimplex ℝ (Fin n))) ''
        (Set.univ : Set (Fin n → ℝ))).Nonempty := by
    refine ⟨(fun s : Fin n → ℝ =>
        sInf
          ((fun x : Fin n → ℝ =>
                simplexL1Payoff L xbar gbar x s) '' standardSimplex ℝ (Fin n))) 0, ?_⟩
    exact ⟨0, by simp, rfl⟩
  refine csSup_le hne_sup ?_
  intro y hy
  rcases hy with ⟨s, -, rfl⟩
  have hne_inf :
      ((fun x =>
            sSup
              ((fun s : Fin n → ℝ =>
                    simplexL1Payoff L xbar gbar x s) ''
                (Set.univ : Set (Fin n → ℝ)))) '' standardSimplex ℝ (Fin n)).Nonempty := by
    rcases hne_simplex with ⟨x0, hx0⟩
    exact ⟨_, ⟨x0, hx0, rfl⟩⟩
  refine le_csInf hne_inf ?_
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  let r : Fin n → ℝ := fun i => gbar i + s i
  let c : ℝ := -∑ i, r i * xbar i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)
  have hbd_inf :
      BddBelow
        ((fun x : Fin n → ℝ =>
              simplexL1Payoff L xbar gbar x s) '' standardSimplex ℝ (Fin n)) := by
    refine ⟨c + sInf (Set.range r), ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hle := ReasLib.Analysis.Convex.sInf_range_le_weighted_sum r x hx
    have hsum :
        ∑ i, r i * (x i - xbar i) =
          (∑ i, r i * x i) - ∑ i, r i * xbar i := by
      calc
        ∑ i, r i * (x i - xbar i) = ∑ i, (r i * x i - r i * xbar i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
        _ = (∑ i, r i * x i) - ∑ i, r i * xbar i := by
          simp [Finset.sum_sub_distrib]
    have hrewrite :
        c + ∑ i, r i * x i =
          (∑ i, r i * (x i - xbar i)) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
      calc
        c + ∑ i, r i * x i =
            (∑ i, r i * x i) - ∑ i, r i * xbar i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
              simp [c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        _ = (∑ i, r i * (x i - xbar i)) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
              simp [hsum]
    have hle' : c + sInf (Set.range r) ≤ c + ∑ i, r i * x i := by
      linarith
    exact hle'.trans_eq hrewrite
  have hle_inf :
      sInf
          ((fun x : Fin n → ℝ =>
                simplexL1Payoff L xbar gbar x s) '' standardSimplex ℝ (Fin n)) ≤
        simplexL1Payoff L xbar gbar x s := by
    exact csInf_le hbd_inf ⟨x, hx, rfl⟩
  let h : Fin n → ℝ := fun i => x i - xbar i
  let a : ℝ := ∑ i, |h i|
  have hsum :
      ∑ i, (gbar i + s i) * h i = (∑ i, gbar i * h i) + ∑ i, s i * h i := by
    calc
      ∑ i, (gbar i + s i) * h i = ∑ i, (gbar i * h i + s i * h i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simp [add_mul]
      _ = (∑ i, gbar i * h i) + ∑ i, s i * h i := by
        simpa using
          (Finset.sum_add_distrib (s := Finset.univ)
            (f := fun i => gbar i * h i) (g := fun i => s i * h i))
  have hsum_le : ∑ i, s i * h i ≤ ‖s‖ * a :=
    CoordinatePairing.dot_le_norm_mul_sum_abs s h
  have hquad :
      ‖s‖ * a - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * L * a ^ (2 : ℕ) :=
    Real.mul_sub_scaled_sq_le (r := ‖s‖) (a := a) (L := L) hL
  have hpoint :
      (∑ i, (gbar i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) ≤
        (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
    have htmp :
        ∑ i, s i * h i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
      linarith [hsum_le, hquad]
    calc
      (∑ i, (gbar i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) =
          (∑ i, gbar i * h i) + (∑ i, s i * h i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) := by
            simp [hsum, sub_eq_add_neg, add_assoc]
      _ ≤ (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
            linarith
  have hsup_eq :
      (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) =
        sSup
          ((fun s : Fin n → ℝ =>
                (∑ i, (gbar i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) ''
            (Set.univ : Set (Fin n → ℝ))) :=
    ReasLib.l1Quadratic_eq_sSup_linf (g := gbar) (h := h) (L := L) hL
  have hsup_eq' :
      sSup
          ((fun s : Fin n → ℝ =>
                (∑ i, (gbar i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) ''
            (Set.univ : Set (Fin n → ℝ))) =
        (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
    simpa using hsup_eq.symm
  have hle_sup :
      simplexL1Payoff L xbar gbar x s ≤
        sSup
          ((fun s : Fin n → ℝ =>
                simplexL1Payoff L xbar gbar x s) '' (Set.univ : Set (Fin n → ℝ))) := by
    calc
      simplexL1Payoff L xbar gbar x s =
          (∑ i, (gbar i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
            rfl
      _ ≤ (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := hpoint
      _ = sSup
          ((fun s : Fin n → ℝ =>
                simplexL1Payoff L xbar gbar x s) '' (Set.univ : Set (Fin n → ℝ))) := by
            simpa [h, simplexL1Payoff] using hsup_eq'.symm
  exact le_trans hle_inf hle_sup

/-- For positive `L`, a feasible saddle point of the ℓ¹ minimax payoff bounds the
infimum of the pointwise suprema by the supremum of the pointwise infima. -/
lemma simplexL1Payoff_inf_sup_le_sup_inf_of_saddle (n : ℕ) (xbar gbar : Fin n → ℝ)
    (L : ℝ) (hL : 0 < L)
    (hsaddle :
      ∃ xstar ∈ standardSimplex ℝ (Fin n), ∃ sstar : Fin n → ℝ,
        (∀ s : Fin n → ℝ,
              simplexL1Payoff L xbar gbar xstar s ≤
                simplexL1Payoff L xbar gbar xstar sstar) ∧
          (∀ x ∈ standardSimplex ℝ (Fin n),
              simplexL1Payoff L xbar gbar xstar sstar ≤
                simplexL1Payoff L xbar gbar x sstar)) :
    sInf
        ((fun x =>
              sSup
                ((fun s : Fin n → ℝ =>
                      simplexL1Payoff L xbar gbar x s) ''
                  (Set.univ : Set (Fin n → ℝ)))) '' standardSimplex ℝ (Fin n)) ≤
      sSup
        ((fun s : Fin n → ℝ =>
              sInf
                ((fun x : Fin n → ℝ =>
                      simplexL1Payoff L xbar gbar x s) '' standardSimplex ℝ (Fin n))) ''
          (Set.univ : Set (Fin n → ℝ))) := by
  classical
  let F := simplexL1Payoff L xbar gbar
  rcases hsaddle with ⟨xstar, hxstar, sstar, hsmax, hsmin⟩
  have hsmax' : ∀ s, F xstar s ≤ F xstar sstar := by
    intro s
    simpa [F] using hsmax s
  have hsmin' : ∀ x ∈ standardSimplex ℝ (Fin n), F xstar sstar ≤ F x sstar := by
    intro x hx
    simpa [F] using hsmin x hx
  have hbd_inf :
      ∀ s : Fin n → ℝ, BddBelow ((fun x : Fin n → ℝ => F x s) '' standardSimplex ℝ (Fin n)) := by
    intro s
    let r : Fin n → ℝ := fun i => gbar i + s i
    let c : ℝ := -∑ i, r i * xbar i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)
    refine ⟨c + sInf (Set.range r), ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hle := ReasLib.Analysis.Convex.sInf_range_le_weighted_sum r x hx
    have hsum :
        ∑ i, r i * (x i - xbar i) =
          (∑ i, r i * x i) - ∑ i, r i * xbar i := by
      calc
        ∑ i, r i * (x i - xbar i) = ∑ i, (r i * x i - r i * xbar i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
        _ = (∑ i, r i * x i) - ∑ i, r i * xbar i := by
          simp [Finset.sum_sub_distrib]
    have hrewrite :
        c + ∑ i, r i * x i =
          (∑ i, r i * (x i - xbar i)) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
      calc
        c + ∑ i, r i * x i =
            (∑ i, r i * x i) - ∑ i, r i * xbar i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
              simp [c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        _ = (∑ i, r i * (x i - xbar i)) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
              simp [hsum]
    have hle' : c + sInf (Set.range r) ≤ c + ∑ i, r i * x i := by
      linarith
    exact hle'.trans_eq hrewrite
  have hle_sup_point :
      ∀ x, F x sstar ≤ sSup ((fun s : Fin n → ℝ => F x s) '' (Set.univ : Set (Fin n → ℝ))) := by
    intro x
    let h : Fin n → ℝ := fun i => x i - xbar i
    let a : ℝ := ∑ i, |h i|
    have hsum :
        ∑ i, (gbar i + sstar i) * h i = (∑ i, gbar i * h i) + ∑ i, sstar i * h i := by
      calc
        ∑ i, (gbar i + sstar i) * h i = ∑ i, (gbar i * h i + sstar i * h i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [add_mul]
        _ = (∑ i, gbar i * h i) + ∑ i, sstar i * h i := by
          simpa using
            (Finset.sum_add_distrib (s := Finset.univ)
              (f := fun i => gbar i * h i) (g := fun i => sstar i * h i))
    have hsum_le : ∑ i, sstar i * h i ≤ ‖sstar‖ * a :=
      CoordinatePairing.dot_le_norm_mul_sum_abs sstar h
    have hquad :
        ‖sstar‖ * a - (1 / (2 * L)) * ‖sstar‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * L * a ^ (2 : ℕ) :=
      Real.mul_sub_scaled_sq_le (r := ‖sstar‖) (a := a) (L := L) hL
    have hpoint :
        (∑ i, (gbar i + sstar i) * h i) - (1 / (2 * L)) * ‖sstar‖ ^ (2 : ℕ) ≤
          (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
      have htmp :
          ∑ i, sstar i * h i - (1 / (2 * L)) * ‖sstar‖ ^ (2 : ℕ) ≤
            (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
        linarith [hsum_le, hquad]
      calc
        (∑ i, (gbar i + sstar i) * h i) - (1 / (2 * L)) * ‖sstar‖ ^ (2 : ℕ) =
            (∑ i, gbar i * h i) + (∑ i, sstar i * h i - (1 / (2 * L)) * ‖sstar‖ ^ (2 : ℕ)) := by
              simp [hsum, sub_eq_add_neg, add_assoc]
        _ ≤ (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
              linarith
    have hsup_eq :
        (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) =
          sSup
            ((fun s : Fin n → ℝ =>
                  (∑ i, (gbar i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) ''
              (Set.univ : Set (Fin n → ℝ))) :=
      ReasLib.l1Quadratic_eq_sSup_linf (g := gbar) (h := h) (L := L) hL
    have hsup_eq' :
        sSup
            ((fun s : Fin n → ℝ =>
                  (∑ i, (gbar i + s i) * h i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) ''
              (Set.univ : Set (Fin n → ℝ))) =
          (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
      simpa using hsup_eq.symm
    calc
      F x sstar =
          (∑ i, (gbar i + sstar i) * h i) - (1 / (2 * L)) * ‖sstar‖ ^ (2 : ℕ) := by
            simp [F, simplexL1Payoff, h]
      _ ≤ (∑ i, gbar i * h i) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := hpoint
      _ = sSup ((fun s : Fin n → ℝ => F x s) '' (Set.univ : Set (Fin n → ℝ))) := by
            simpa [F, simplexL1Payoff, h] using hsup_eq'.symm
  have hbd_left :
      BddBelow
        ((fun x =>
              sSup ((fun s : Fin n → ℝ => F x s) '' (Set.univ : Set (Fin n → ℝ)))) ''
          standardSimplex ℝ (Fin n)) := by
    refine ⟨F xstar sstar, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have hle1 : F xstar sstar ≤ F x sstar := hsmin' x hx
    have hle2 : F x sstar ≤ sSup ((fun s : Fin n → ℝ => F x s) '' (Set.univ : Set (Fin n → ℝ))) :=
      hle_sup_point x
    exact hle1.trans hle2
  have hleft :
      sInf
          ((fun x =>
                sSup ((fun s : Fin n → ℝ => F x s) '' (Set.univ : Set (Fin n → ℝ)))) ''
            standardSimplex ℝ (Fin n)) ≤
        sSup ((fun s : Fin n → ℝ => F xstar s) '' (Set.univ : Set (Fin n → ℝ))) := by
    exact csInf_le hbd_left ⟨xstar, hxstar, rfl⟩
  have hsup_nonempty :
      ((fun s : Fin n → ℝ => F xstar s) '' (Set.univ : Set (Fin n → ℝ))).Nonempty := by
    refine ⟨F xstar 0, ?_⟩
    exact ⟨0, by simp, rfl⟩
  have hsup_bdd :
      BddAbove ((fun s : Fin n → ℝ => F xstar s) '' (Set.univ : Set (Fin n → ℝ))) := by
    refine ⟨F xstar sstar, ?_⟩
    intro y hy
    rcases hy with ⟨s, -, rfl⟩
    exact hsmax' s
  have hsSup_eq :
      sSup ((fun s : Fin n → ℝ => F xstar s) '' (Set.univ : Set (Fin n → ℝ))) = F xstar sstar := by
    apply le_antisymm
    · refine csSup_le hsup_nonempty ?_
      intro y hy
      rcases hy with ⟨s, -, rfl⟩
      exact hsmax' s
    · exact le_csSup hsup_bdd ⟨sstar, by simp, rfl⟩
  have hleft' :
      sInf
          ((fun x =>
                sSup ((fun s : Fin n → ℝ => F x s) '' (Set.univ : Set (Fin n → ℝ)))) ''
            standardSimplex ℝ (Fin n)) ≤
        F xstar sstar := by
    exact le_trans hleft (le_of_eq hsSup_eq)
  have hInf_eq :
      sInf ((fun x : Fin n → ℝ => F x sstar) '' standardSimplex ℝ (Fin n)) = F xstar sstar := by
    apply le_antisymm
    · exact csInf_le (hbd_inf sstar) ⟨xstar, hxstar, rfl⟩
    · refine le_csInf ?_ ?_
      · exact ⟨F xstar sstar, ⟨xstar, hxstar, rfl⟩⟩
      · intro y hy
        rcases hy with ⟨x, hx, rfl⟩
        exact hsmin' x hx
  have hbd_right :
      BddAbove
        ((fun s : Fin n → ℝ =>
              sInf ((fun x : Fin n → ℝ => F x s) '' standardSimplex ℝ (Fin n))) ''
          (Set.univ : Set (Fin n → ℝ))) := by
    refine ⟨F xstar sstar, ?_⟩
    intro y hy
    rcases hy with ⟨s, -, rfl⟩
    have hle : sInf ((fun x : Fin n → ℝ => F x s) '' standardSimplex ℝ (Fin n)) ≤ F xstar s := by
      exact csInf_le (hbd_inf s) ⟨xstar, hxstar, rfl⟩
    exact hle.trans (hsmax' s)
  have hright :
      F xstar sstar ≤
        sSup
          ((fun s : Fin n → ℝ =>
                sInf ((fun x : Fin n → ℝ => F x s) '' standardSimplex ℝ (Fin n))) ''
            (Set.univ : Set (Fin n → ℝ))) := by
    have hmem :
        sInf ((fun x : Fin n → ℝ => F x sstar) '' standardSimplex ℝ (Fin n)) ∈
          ((fun s : Fin n → ℝ =>
                sInf ((fun x : Fin n → ℝ => F x s) '' standardSimplex ℝ (Fin n))) ''
            (Set.univ : Set (Fin n → ℝ))) := by
      exact ⟨sstar, by simp, rfl⟩
    have hle :
        sInf ((fun x : Fin n → ℝ => F x sstar) '' standardSimplex ℝ (Fin n)) ≤
          sSup
            ((fun s : Fin n → ℝ =>
                  sInf ((fun x : Fin n → ℝ => F x s) '' standardSimplex ℝ (Fin n))) ''
              (Set.univ : Set (Fin n → ℝ))) := le_csSup hbd_right hmem
    simpa [hInf_eq] using hle
  exact le_trans hleft' hright

end Optimization
