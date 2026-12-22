/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StdSimplexMax
public import ReasLib.Analysis.Normed.Lp.QuadraticConjugate
public import Mathlib.Order.SaddlePoint
import ReasLib.Algebra.Order.Ring.Abs
import ReasLib.Algebra.Order.Ring.Quadratic
import ReasLib.Analysis.Convex.StdSimplex
import ReasLib.Analysis.Normed.Lp.Dual
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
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

/-- On a positive-dimensional coordinate space, the continuous ℓ¹-quadratic proximal
objective attains its minimum on the standard simplex for arbitrary `xbar` and `L`. -/
lemma exists_simplexL1PrimalMinimizer (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hn : 0 < n) :
    ∃ xstar ∈ standardSimplex ℝ (Fin n),
      IsMinOn
        (fun x =>
          (∑ i, gbar i * (x i - xbar i)) +
            (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ))
        (standardSimplex ℝ (Fin n)) xstar := by
  let f : (Fin n → ℝ) → ℝ := fun x =>
    (∑ i, gbar i * (x i - xbar i)) + (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ)
  have hlin : Continuous (fun x : Fin n → ℝ => ∑ i, gbar i * (x i - xbar i)) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).sub continuous_const)
  have habs : Continuous (fun x : Fin n → ℝ => ∑ i, |x i - xbar i|) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).abs
  have hf : Continuous f := hlin.add (continuous_const.mul (habs.pow 2))
  exact (isCompact_standardSimplex ℝ (Fin n)).exists_isMinOn
    (stdSimplex_nonempty_of_pos hn) hf.continuousOn

/-- At a simplex minimizer, the coefficient adjusted by the left absolute-value slope
at a positive donor coordinate is bounded by the coefficient adjusted by the right
slope at any receiver coordinate. -/
private lemma simplexL1Primal_transfer_le (n : ℕ) (xbar gbar xstar : Fin n → ℝ)
    (L : ℝ) (hL : 0 < L) (hxstar : xstar ∈ standardSimplex ℝ (Fin n))
    (hxmin :
      IsMinOn
        (fun x =>
          (∑ i, gbar i * (x i - xbar i)) +
            (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ))
        (standardSimplex ℝ (Fin n)) xstar)
    {i j : Fin n} (hpos : 0 < xstar i) :
    let h : Fin n → ℝ := fun k => xstar k - xbar k
    let a : ℝ := ∑ k, |h k|
    gbar i + L * a * Real.absLeftSlope (h i) ≤
      gbar j + L * a * Real.absRightSlope (h j) := by
  classical
  let Φ : (Fin n → ℝ) → ℝ := fun x =>
    (∑ k, gbar k * (x k - xbar k)) +
      (1 / 2 : ℝ) * L * (∑ k, |x k - xbar k|) ^ (2 : ℕ)
  let h : Fin n → ℝ := fun k => xstar k - xbar k
  let a : ℝ := ∑ k, |h k|
  by_cases hij : i = j
  · subst hij
    have ha_nonneg : 0 ≤ a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hLa_nonneg : 0 ≤ L * a := mul_nonneg (le_of_lt hL) ha_nonneg
    have hsign : Real.absLeftSlope (h i) ≤ Real.absRightSlope (h i) := by
      by_cases hpos' : 0 < h i
      · have hnotneg : ¬ h i < 0 := by linarith
        have hsm : Real.absLeftSlope (h i) = 1 := by
          simp [Real.absLeftSlope, hpos']
        have hsp : Real.absRightSlope (h i) = 1 := by
          simp [Real.absRightSlope, hnotneg]
        linarith [hsm, hsp]
      · by_cases hneg' : h i < 0
        · have hsm : Real.absLeftSlope (h i) = -1 := by
            simp [Real.absLeftSlope, hpos']
          have hsp : Real.absRightSlope (h i) = -1 := by
            simp [Real.absRightSlope, hneg']
          linarith [hsm, hsp]
        · have hzero : h i = 0 := by linarith
          have hsm : Real.absLeftSlope (h i) = -1 := by
            simp [Real.absLeftSlope, hzero]
          have hsp : Real.absRightSlope (h i) = 1 := by
            simp [Real.absRightSlope, hzero]
          linarith [hsm, hsp]
    have hmul :
        L * a * Real.absLeftSlope (h i) ≤
          L * a * Real.absRightSlope (h i) :=
      mul_le_mul_of_nonneg_left hsign hLa_nonneg
    linarith
  · let Δ : ℝ :=
      Real.absRightSlope (h j) - Real.absLeftSlope (h i)
    let A : ℝ := gbar j - gbar i + L * a * Δ
    let B : ℝ := (1 / 2 : ℝ) * L * Δ ^ (2 : ℕ)
    let t0 : ℝ :=
      min (xstar i)
        (min (if 0 < h i then h i else xstar i) (if h j < 0 then -h j else xstar i))
    have ht0_pos : 0 < t0 := by
      have hpos_hi :
          0 < (if 0 < h i then h i else xstar i) := by
        by_cases hhi : 0 < h i
        · simp [hhi]
        · simp [hhi, hpos]
      have hpos_hj :
          0 < (if h j < 0 then -h j else xstar i) := by
        by_cases hhj : h j < 0
        · have hneg : 0 < -h j := by linarith
          simp [hhj, hneg]
        · simp [hhj, hpos]
      have : 0 < min (xstar i)
          (min (if 0 < h i then h i else xstar i) (if h j < 0 then -h j else xstar i)) := by
        refine (lt_min_iff).2 ?_
        refine ⟨hpos, ?_⟩
        exact (lt_min_iff).2 ⟨hpos_hi, hpos_hj⟩
      simpa [t0] using this
    have hineq :
        ∀ t, 0 < t → t ≤ t0 → 0 ≤ t * A + t ^ (2 : ℕ) * B := by
      intro t htpos htle
      have ht_nonneg : 0 ≤ t := le_of_lt htpos
      have htle_xstar : t ≤ xstar i := by
        have ht0_le : t0 ≤ xstar i := by
          simp [t0]
        exact le_trans htle ht0_le
      have htle_hi : 0 < h i → t ≤ h i := by
        intro hhi
        have ht0_le :
            t0 ≤ min (h i) (if h j < 0 then -h j else xstar i) := by
          simp [t0, hhi]
        have ht0_le' : t0 ≤ h i := by
          exact le_trans ht0_le (min_le_left _ _)
        exact le_trans htle ht0_le'
      have htle_hj : h j < 0 → t ≤ -h j := by
        intro hhj
        have ht0_le :
            t0 ≤ min (if 0 < h i then h i else xstar i) (-h j) := by
          simp [t0, hhj]
        have ht0_le' : t0 ≤ -h j := by
          exact le_trans ht0_le (min_le_right _ _)
        exact le_trans htle ht0_le'
      let x' : Fin n → ℝ := fun k =>
        if k = i then xstar k - t else if k = j then xstar k + t else xstar k
      have hx' : x' ∈ standardSimplex ℝ (Fin n) := by
        have hshift : x' = xstar + t • (Pi.single j 1 - Pi.single i 1) := by
          funext k
          by_cases hki : k = i
          · subst k
            simp [x', Pi.add_apply, Pi.smul_apply, hij, sub_eq_add_neg]
          · by_cases hkj : k = j
            · subst k
              simp [x', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hki]
            · simp [x', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hki, hkj]
        rw [hshift]
        exact shiftMass_mem_stdSimplex hxstar i j ht_nonneg htle_xstar
      have hmin : Φ xstar ≤ Φ x' := (isMinOn_iff).1 hxmin x' hx'
      have hlin :
          ∑ k, gbar k * (x' k - xbar k) =
            (∑ k, gbar k * h k) + t * (gbar j - gbar i) := by
        have hpoint :
            ∀ k,
              gbar k * (x' k - xbar k) =
                gbar k * h k + gbar k *
                  (if k = i then -t else if k = j then t else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki
            simp [x', h, sub_eq_add_neg, add_comm, mul_add, mul_comm]
            ring_nf
          · by_cases hkj : k = j
            · subst hkj
              simp [x', h, hki, sub_eq_add_neg, add_comm, add_assoc, mul_add, mul_comm]
            · simp [x', h, hki, hkj, sub_eq_add_neg, add_comm, mul_add, mul_comm]
        have hsum :
            ∑ k, gbar k * (x' k - xbar k) =
              ∑ k, (gbar k * h k +
                gbar k * (if k = i then -t else if k = j then t else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          simp [hpoint k]
        have hsum' :
            ∑ k, (gbar k * h k +
                gbar k * (if k = i then -t else if k = j then t else 0)) =
              (∑ k, gbar k * h k) +
                ∑ k, gbar k * (if k = i then -t else if k = j then t else 0) := by
          simpa using
            (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))
              (f := fun k => gbar k * h k)
              (g := fun k => gbar k * (if k = i then -t else if k = j then t else 0)))
        have hsum_delta :
            ∑ k, gbar k * (if k = i then -t else if k = j then t else 0) =
              gbar i * (-t) + gbar j * t := by
          classical
          have hdelta :
              ∀ k,
                gbar k * (if k = i then -t else if k = j then t else 0) =
                  (if k = i then gbar k * (-t) else 0) +
                    (if k = j then gbar k * t else 0) := by
            intro k
            by_cases hki : k = i
            · subst hki
              simp [hij]
            · by_cases hkj : k = j
              · subst hkj
                simp [hki]
              · simp [hki, hkj]
          calc
            ∑ k, gbar k * (if k = i then -t else if k = j then t else 0) =
                ∑ k, ((if k = i then gbar k * (-t) else 0) +
                  (if k = j then gbar k * t else 0)) := by
                  refine Finset.sum_congr rfl ?_
                  intro k hk
                  simp [hdelta k]
            _ =
                (∑ k, if k = i then gbar k * (-t) else 0) +
                  ∑ k, if k = j then gbar k * t else 0 := by
                  simpa using
                    (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))
                      (f := fun k => if k = i then gbar k * (-t) else 0)
                      (g := fun k => if k = j then gbar k * t else 0))
            _ = gbar i * (-t) + gbar j * t := by
                  simp
        calc
          ∑ k, gbar k * (x' k - xbar k) =
              (∑ k, gbar k * h k) +
                ∑ k, gbar k * (if k = i then -t else if k = j then t else 0) := by
              simpa [hsum] using hsum'
          _ = (∑ k, gbar k * h k) + (gbar i * (-t) + gbar j * t) := by
              rw [hsum_delta]
          _ = (∑ k, gbar k * h k) + t * (gbar j - gbar i) := by
              ring
      have habs :
          ∑ k, |x' k - xbar k| =
            a + t * (Real.absRightSlope (h j) -
              Real.absLeftSlope (h i)) := by
        have hpoint :
            ∀ k,
              |x' k - xbar k| =
                |h k| +
                  (if k = i then |h i - t| - |h i|
                    else if k = j then |h j + t| - |h j| else 0) := by
          intro k
          by_cases hki : k = i
          · subst hki
            simp [x', h, sub_eq_add_neg]
            ring_nf
          · by_cases hkj : k = j
            · subst hkj
              simp [x', h, hki, sub_eq_add_neg]
              ring_nf
            · simp [x', h, hki, hkj]
        have hsum :
            ∑ k, |x' k - xbar k| =
              ∑ k, (|h k| +
                (if k = i then |h i - t| - |h i|
                  else if k = j then |h j + t| - |h j| else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          simp [hpoint k]
        have hsum' :
            ∑ k, (|h k| +
                (if k = i then |h i - t| - |h i|
                  else if k = j then |h j + t| - |h j| else 0)) =
              (∑ k, |h k|) +
                ∑ k, (if k = i then |h i - t| - |h i|
                  else if k = j then |h j + t| - |h j| else 0) := by
          simpa using
            (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))
              (f := fun k => |h k|)
              (g := fun k =>
                if k = i then |h i - t| - |h i|
                else if k = j then |h j + t| - |h j| else 0))
        have hsum_delta :
            ∑ k, (if k = i then |h i - t| - |h i|
                else if k = j then |h j + t| - |h j| else 0) =
              (|h i - t| - |h i|) + (|h j + t| - |h j|) := by
          classical
          have hdelta :
              ∀ k,
                (if k = i then |h i - t| - |h i|
                  else if k = j then |h j + t| - |h j| else 0) =
                  (if k = i then |h i - t| - |h i| else 0) +
                    (if k = j then |h j + t| - |h j| else 0) := by
            intro k
            by_cases hki : k = i
            · subst hki
              simp [hij]
            · by_cases hkj : k = j
              · subst hkj
                simp [hki]
              · simp [hki, hkj]
          calc
            ∑ k, (if k = i then |h i - t| - |h i|
                else if k = j then |h j + t| - |h j| else 0) =
                ∑ k, ((if k = i then |h i - t| - |h i| else 0) +
                  (if k = j then |h j + t| - |h j| else 0)) := by
                  refine Finset.sum_congr rfl ?_
                  intro k hk
                  simp [hdelta k]
            _ =
                (∑ k, if k = i then |h i - t| - |h i| else 0) +
                  ∑ k, if k = j then |h j + t| - |h j| else 0 := by
                  simpa using
                    (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin n)))
                      (f := fun k => if k = i then |h i - t| - |h i| else 0)
                      (g := fun k => if k = j then |h j + t| - |h j| else 0))
            _ = (|h i - t| - |h i|) + (|h j + t| - |h j|) := by
                  simp
        have hsub :
            |h i - t| = |h i| - Real.absLeftSlope (h i) * t := by
          refine Real.abs_sub_eq_sub_absLeftSlope_mul (z := h i) (t := t) ht_nonneg ?_
          exact htle_hi
        have hadd :
            |h j + t| = |h j| + Real.absRightSlope (h j) * t := by
          refine Real.abs_add_eq_add_absRightSlope_mul (z := h j) (t := t) ht_nonneg ?_
          exact htle_hj
        have hdelta :
            (|h i - t| - |h i|) + (|h j + t| - |h j|) =
              t * (Real.absRightSlope (h j) -
                Real.absLeftSlope (h i)) := by
          have hsub' : |h i - t| - |h i| = -Real.absLeftSlope (h i) * t := by
            linarith [hsub]
          have hadd' : |h j + t| - |h j| = Real.absRightSlope (h j) * t := by
            linarith [hadd]
          calc
            (|h i - t| - |h i|) + (|h j + t| - |h j|) =
                (-Real.absLeftSlope (h i) * t) +
                  (Real.absRightSlope (h j) * t) := by
                simp [hsub', hadd']
            _ = t * (Real.absRightSlope (h j) -
                  Real.absLeftSlope (h i)) := by ring
        calc
          ∑ k, |x' k - xbar k| =
              (∑ k, |h k|) +
                ∑ k, (if k = i then |h i - t| - |h i|
                  else if k = j then |h j + t| - |h j| else 0) := by
                simpa [hsum] using hsum'
          _ = (∑ k, |h k|) + ((|h i - t| - |h i|) + (|h j + t| - |h j|)) := by
                simp [hsum_delta]
          _ = a + t * (Real.absRightSlope (h j) -
                Real.absLeftSlope (h i)) := by
                simp [a, hdelta]
      have hdiff :
          Φ x' - Φ xstar = t * A + t ^ (2 : ℕ) * B := by
        have hphi_x' :
            Φ x' =
              (∑ k, gbar k * h k) + t * (gbar j - gbar i) +
                (1 / 2 : ℝ) * L * (a +
                  t * (Real.absRightSlope (h j) -
                    Real.absLeftSlope (h i))) ^ (2 : ℕ) := by
          simp [Φ, hlin, habs, a, h, add_comm, add_left_comm, mul_assoc]
        have hphi_xstar :
            Φ xstar = (∑ k, gbar k * h k) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ) := by
          simp [Φ, h, a]
        calc
          Φ x' - Φ xstar =
              ((∑ k, gbar k * h k) + t * (gbar j - gbar i) +
                (1 / 2 : ℝ) * L *
                  (a + t * (Real.absRightSlope (h j) -
                    Real.absLeftSlope (h i))) ^ (2 : ℕ)) -
                ((∑ k, gbar k * h k) + (1 / 2 : ℝ) * L * a ^ (2 : ℕ)) := by
              simp [hphi_x', hphi_xstar]
          _ = t * A + t ^ (2 : ℕ) * B := by
              simp [A, B, Δ]
              ring
      have hnonneg : 0 ≤ Φ x' - Φ xstar := by linarith
      simpa [hdiff] using hnonneg
    have hB_nonneg : 0 ≤ B := by
      have hΔ_nonneg : 0 ≤ Δ ^ (2 : ℕ) := by
        simpa [pow_two] using (sq_nonneg Δ)
      have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
      exact mul_nonneg (mul_nonneg hhalf_nonneg (le_of_lt hL)) hΔ_nonneg
    have hA_nonneg :=
      Real.nonneg_of_nonneg_small_mul_add_sq_mul (A := A) (B := B) (t0 := t0)
        hB_nonneg ht0_pos hineq
    linarith [hA_nonneg]

/-- For positive `L`, a feasible ℓ¹-quadratic primal minimizer admits a dual certificate.
Its entries match the displacement signs away from zero and are bounded in absolute value
by `L` times the ℓ¹ displacement. The shifted coefficients are constant on the positive
support of the minimizer and bounded below by that constant everywhere. -/
lemma exists_simplexL1DualCertificate (n : ℕ) (xbar gbar xstar : Fin n → ℝ)
    (L : ℝ) (hL : 0 < L) (hxstar : xstar ∈ standardSimplex ℝ (Fin n))
    (hxmin :
      IsMinOn
        (fun x =>
          (∑ i, gbar i * (x i - xbar i)) +
            (1 / 2 : ℝ) * L * (∑ i, |x i - xbar i|) ^ (2 : ℕ))
        (standardSimplex ℝ (Fin n)) xstar) :
    let h : Fin n → ℝ := fun i => xstar i - xbar i
    let a : ℝ := ∑ i, |h i|
    ∃ c : ℝ, ∃ sstar : Fin n → ℝ,
      (∀ i, h i ≠ 0 → sstar i = L * a * Real.sign (h i)) ∧
      (∀ i, |sstar i| ≤ L * a) ∧
      (∀ i, 0 < xstar i → gbar i + sstar i = c) ∧
      (∀ i, c ≤ gbar i + sstar i) := by
  classical
  let h : Fin n → ℝ := fun i => xstar i - xbar i
  let a : ℝ := ∑ i, |h i|
  have ha_nonneg : 0 ≤ a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hLa_nonneg : 0 ≤ L * a := mul_nonneg (le_of_lt hL) ha_nonneg
  have hexpos := exists_pos_of_mem_stdSimplex hxstar
  let I : Finset (Fin n) := Finset.univ.filter (fun i => 0 < xstar i)
  have hI_nonempty : I.Nonempty := by
    rcases hexpos with ⟨i, hpos⟩
    refine ⟨i, ?_⟩
    simp [I, hpos]
  let ℓ : Fin n → ℝ := fun i => gbar i + L * a * Real.absLeftSlope (h i)
  let u : Fin n → ℝ := fun i => gbar i + L * a * Real.absRightSlope (h i)
  let c : ℝ := I.sup' hI_nonempty ℓ
  have htransfer : ∀ i, 0 < xstar i → ∀ j, ℓ i ≤ u j := by
    intro i hpos j
    have hineq :=
      simplexL1Primal_transfer_le (n := n) (xbar := xbar)
        (gbar := gbar) (xstar := xstar) (L := L) hL hxstar hxmin (i := i) (j := j) hpos
    simpa [h, a, ℓ, u] using hineq
  have hcle : ∀ j, c ≤ u j := by
    intro j
    have hsup : I.sup' hI_nonempty ℓ ≤ u j := by
      refine (Finset.sup'_le_iff (s := I) (H := hI_nonempty) (f := ℓ) (a := u j)).2 ?_
      intro i hi
      have hpos : 0 < xstar i := by
        simpa [I] using hi
      exact htransfer i hpos j
    simpa [c] using hsup
  let sstar : Fin n → ℝ := fun i =>
    if h i ≠ 0 then L * a * Real.sign (h i) else max (-L * a) (min (c - gbar i) (L * a))
  have hmatch : ∀ i, h i ≠ 0 → sstar i = L * a * Real.sign (h i) := by
    intro i hi
    simp [sstar, hi]
  have hbound : ∀ i, |sstar i| ≤ L * a := by
    intro i
    by_cases hi0 : h i = 0
    · have hupper : sstar i ≤ L * a := by
        have h1 : min (c - gbar i) (L * a) ≤ L * a := min_le_right _ _
        have h2 : -L * a ≤ L * a := by linarith [hLa_nonneg]
        have hmax : max (-L * a) (min (c - gbar i) (L * a)) ≤ L * a :=
          max_le_iff.mpr ⟨h2, h1⟩
        simpa [sstar, hi0] using hmax
      have hlower : -(L * a) ≤ sstar i := by
        simp [sstar, hi0]
      exact (abs_le.mpr ⟨hlower, hupper⟩)
    · have hsign_abs : |Real.sign (h i)| = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero (h i) hi0 with hneg | hpos
        · simp [hneg]
        · simp [hpos]
      have habs : |sstar i| = |L * a| * |Real.sign (h i)| := by
        simp [sstar, hi0, abs_mul, mul_left_comm, mul_comm]
      have hEq : |sstar i| = L * a := by
        calc
          |sstar i| = |L * a| * |Real.sign (h i)| := habs
          _ = |L * a| := by simp [hsign_abs]
          _ = L * a := by simp [abs_of_nonneg hLa_nonneg]
      exact le_of_eq hEq
  have hle_c : ∀ i, 0 < xstar i → ℓ i ≤ c := by
    intro i hpos
    have hi_mem : i ∈ I := by
      simp [I, hpos]
    have hle : ℓ i ≤ I.sup' hI_nonempty ℓ := by
      exact Finset.le_sup' (s := I) (f := ℓ) hi_mem
    simpa [c] using hle
  have hconst : ∀ i, 0 < xstar i → gbar i + sstar i = c := by
    intro i hpos
    by_cases hi0 : h i = 0
    · have hℓ : ℓ i ≤ c := hle_c i hpos
      have hc : c ≤ u i := hcle i
      have hℓ' : gbar i - L * a ≤ c := by
        simpa [ℓ, Real.absLeftSlope, hi0, sub_eq_add_neg] using hℓ
      have hc' : c ≤ gbar i + L * a := by
        simpa [u, Real.absRightSlope, hi0] using hc
      have hbetween1 : -L * a ≤ c - gbar i := by
        linarith [hℓ']
      have hbetween2 : c - gbar i ≤ L * a := by
        linarith [hc']
      have hbetween : -L * a ≤ c - gbar i ∧ c - gbar i ≤ L * a := ⟨hbetween1, hbetween2⟩
      have hmin : min (c - gbar i) (L * a) = c - gbar i := by
        exact min_eq_left hbetween.2
      have hmax : max (-(L * a)) (c - gbar i) = c - gbar i := by
        have hbetween1' : -(L * a) ≤ c - gbar i := by
          linarith [hbetween1]
        exact max_eq_right hbetween1'
      have hsstar : sstar i = c - gbar i := by
        have hs1 : sstar i = max (-L * a) (min (c - gbar i) (L * a)) := by
          simp [sstar, hi0]
        have hs2 : sstar i = max (-L * a) (c - gbar i) := by
          simpa [hmin] using hs1
        simpa [hmax] using hs2
      calc
        gbar i + sstar i = gbar i + (c - gbar i) := by simp [hsstar]
        _ = c := by ring
    · have hℓ : ℓ i ≤ c := hle_c i hpos
      have hc : c ≤ u i := hcle i
      have hminus : Real.absLeftSlope (h i) = Real.sign (h i) :=
        Real.absLeftSlope_eq_sign_of_ne_zero hi0
      have hplus : Real.absRightSlope (h i) = Real.sign (h i) :=
        Real.absRightSlope_eq_sign_of_ne_zero hi0
      have hℓu : ℓ i = u i := by
        simp [ℓ, u, hminus, hplus]
      have hc_le : c ≤ ℓ i := by
        simpa [hℓu] using hc
      have hceq : c = ℓ i := le_antisymm hc_le hℓ
      have hsstar : sstar i = L * a * Real.sign (h i) := hmatch i hi0
      calc
        gbar i + sstar i = gbar i + L * a * Real.sign (h i) := by simp [hsstar]
        _ = gbar i + L * a * Real.absLeftSlope (h i) := by simp [hminus]
        _ = ℓ i := by simp [ℓ]
        _ = c := by simp [hceq]
  have hboundR : ∀ i, c ≤ gbar i + sstar i := by
    intro i
    by_cases hi0 : h i = 0
    · have hc : c ≤ u i := hcle i
      have hc' : c ≤ gbar i + L * a := by
        simpa [u, Real.absRightSlope, hi0] using hc
      have hmin : min (c - gbar i) (L * a) = c - gbar i := by
        have : c - gbar i ≤ L * a := by linarith
        exact min_eq_left this
      have hle : c - gbar i ≤ sstar i := by
        simp [sstar, hi0, hmin]
      have := add_le_add_left hle (gbar i)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    · have hc : c ≤ u i := hcle i
      have hplus : Real.absRightSlope (h i) = Real.sign (h i) :=
        Real.absRightSlope_eq_sign_of_ne_zero hi0
      have hsstar : sstar i = L * a * Real.sign (h i) := hmatch i hi0
      have : c ≤ gbar i + L * a * Real.sign (h i) := by
        simpa [u, hplus] using hc
      simpa [hsstar] using this
  exact ⟨c, sstar, hmatch, hbound, hconst, hboundR⟩

/-- A simplex point minimizes the linear displacement pairing if its coefficients
equal a global lower bound on its positive support. -/
private lemma simplexL1Payoff_displaced_linear_le (n : ℕ) (xbar xstar r : Fin n → ℝ) {c : ℝ}
    (hxstar : xstar ∈ standardSimplex ℝ (Fin n))
    (hconst : ∀ i, 0 < xstar i → r i = c)
    (hbound : ∀ i, c ≤ r i) :
    ∀ x ∈ standardSimplex ℝ (Fin n),
      ∑ i, r i * (xstar i - xbar i) ≤ ∑ i, r i * (x i - xbar i) := by
  classical
  intro x hx
  have hdisp := (dotProduct_sub_nonneg_on_stdSimplex_iff_exists_multiplier
    (g := r) hxstar).2 ⟨c, hconst, fun i _ => hbound i⟩ x hx
  rw [dotProduct_sub] at hdisp
  have hlin : (∑ i, r i * xstar i) ≤ ∑ i, r i * x i := by
    simpa only [dotProduct] using sub_nonneg.mp hdisp
  have hsum :
      ∀ y : Fin n → ℝ,
        ∑ i, r i * (y i - xbar i) = (∑ i, r i * y i) - ∑ i, r i * xbar i := by
    intro y
    calc
      ∑ i, r i * (y i - xbar i) = ∑ i, (r i * y i - r i * xbar i) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
      _ = (∑ i, r i * y i) - ∑ i, r i * xbar i := by
        simp [Finset.sum_sub_distrib]
  have hlin' :
      (∑ i, r i * xstar i) - ∑ i, r i * xbar i ≤
        (∑ i, r i * x i) - ∑ i, r i * xbar i := by
    exact sub_le_sub_right hlin _
  simpa [hsum x, hsum xstar] using hlin'

/-- For positive `L` and a nonempty finite simplex, the ℓ¹-quadratic proximal payoff
has a saddle point with feasible primal coordinate and unrestricted dual coordinate. -/
lemma exists_simplexL1Payoff_saddlePoint (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hL : 0 < L) (hn : 0 < n) :
    ∃ xstar ∈ standardSimplex ℝ (Fin n), ∃ sstar : Fin n → ℝ,
      IsSaddlePointOn (standardSimplex ℝ (Fin n)) Set.univ (simplexL1Payoff L xbar gbar)
        xstar sstar := by
  obtain ⟨xstar, hxstar, hxmin⟩ := exists_simplexL1PrimalMinimizer n xbar gbar L hn
  obtain ⟨c, sstar, hmatch, hbound, hconst, hboundR⟩ :=
    exists_simplexL1DualCertificate n xbar gbar xstar L hL hxstar hxmin
  refine ⟨xstar, hxstar, sstar, ?_⟩
  intro x hx s _
  have hsmax : simplexL1Payoff L xbar gbar xstar s ≤ simplexL1Payoff L xbar gbar xstar sstar :=
    ReasLib.l1Quadratic_linf_payoff_le_of_sign_match gbar (fun i => xstar i - xbar i) sstar L
      hL hmatch hbound s
  have hsmin : simplexL1Payoff L xbar gbar xstar sstar ≤ simplexL1Payoff L xbar gbar x sstar :=
    sub_le_sub_right
      (simplexL1Payoff_displaced_linear_le n xbar xstar (fun i => gbar i + sstar i)
        hxstar hconst hboundR x hx) _
  exact hsmax.trans hsmin

/-- For positive `L`, the real infimum over the simplex of dual suprema equals the
supremum over all dual vectors of primal infima, including when the simplex is empty. -/
lemma simplexL1Payoff_inf_sup_eq_sup_inf (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hL : 0 < L) :
    sInf
        ((fun x =>
            sSup ((simplexL1Payoff L xbar gbar x) '' (Set.univ : Set (Fin n → ℝ)))) ''
          standardSimplex ℝ (Fin n)) =
      sSup
        ((fun s =>
            sInf ((fun x => simplexL1Payoff L xbar gbar x s) '' standardSimplex ℝ (Fin n))) ''
          (Set.univ : Set (Fin n → ℝ))) := by
  by_cases hn : 0 < n
  · refine le_antisymm ?_ (simplexL1Payoff_sup_inf_le_inf_sup n xbar gbar L hn hL)
    obtain ⟨xstar, hxstar, sstar, hsaddle⟩ :=
      exists_simplexL1Payoff_saddlePoint n xbar gbar L hL hn
    exact simplexL1Payoff_inf_sup_le_sup_inf_of_saddle n xbar gbar L hL
      ⟨xstar, hxstar, sstar, fun s => hsaddle xstar hxstar s (Set.mem_univ s),
        fun x hx => hsaddle x hx sstar (Set.mem_univ sstar)⟩
  · have hzero : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    simp [standardSimplex_of_isEmpty_index, Set.image_univ, Set.range_const]

/-- After the min-max exchange, the inner simplex minimization equals the minimum coefficient. -/
lemma simplexL1ProxValue_eq_dualSup (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hxbar : xbar ∈ standardSimplex ℝ (Fin n)) (hL : 0 < L) :
    simplexL1ProxValue n xbar gbar L =
      sSup
        ((fun s : Fin n → ℝ =>
              (-∑ i, (gbar i + s i) * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) +
                sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n)))) ''
          (Set.univ : Set (Fin n → ℝ))) := by
  classical
  have hminimax :=
    simplexL1ProxValue_eq_inf_sup n xbar gbar L hL
  have hswap :=
    Optimization.simplexL1Payoff_inf_sup_eq_sup_inf n xbar gbar L hL
  have hswap' :
      simplexL1ProxValue n xbar gbar L =
        sSup
          ((fun s : Fin n → ℝ =>
                sInf
                  ((fun x : Fin n → ℝ =>
                        (∑ i, (gbar i + s i) * (x i - xbar i)) -
                          (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) '' standardSimplex ℝ (Fin n))) ''
            (Set.univ : Set (Fin n → ℝ))) := by
    calc
      simplexL1ProxValue n xbar gbar L =
          sInf
            ((fun x =>
                  sSup
                    ((fun s : Fin n → ℝ =>
                          (∑ i, (gbar i + s i) * (x i - xbar i)) -
                            (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) ''
                      (Set.univ : Set (Fin n → ℝ)))) '' standardSimplex ℝ (Fin n)) := by
        simpa only [simplexL1Payoff] using hminimax
      _ =
          sSup
            ((fun s : Fin n → ℝ =>
                  sInf
                    ((fun x : Fin n → ℝ =>
                          (∑ i, (gbar i + s i) * (x i - xbar i)) -
                            (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) '' standardSimplex ℝ (Fin n))) ''
              (Set.univ : Set (Fin n → ℝ))) := by
        exact hswap
  have hpoint :
      ∀ s : Fin n → ℝ,
        sInf
            ((fun x : Fin n → ℝ =>
                  (∑ i, (gbar i + s i) * (x i - xbar i)) -
                    (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) '' standardSimplex ℝ (Fin n)) =
          (-∑ i, (gbar i + s i) * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) +
            sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n))) := by
    intro s
    let r : Fin n → ℝ := fun i => gbar i + s i
    have hsum : ∀ x : Fin n → ℝ,
        ∑ i, r i * (x i - xbar i) = (∑ i, r i * x i) - ∑ i, r i * xbar i := by
      intro x
      calc
        ∑ i, r i * (x i - xbar i) = ∑ i, (r i * x i - r i * xbar i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring
        _ = (∑ i, r i * x i) - ∑ i, r i * xbar i := by
          simp [Finset.sum_sub_distrib]
    let c : ℝ := (-∑ i, r i * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)
    have hrewrite :
        ∀ x : Fin n → ℝ,
          c + ∑ i, r i * x i =
            (∑ i, r i * (x i - xbar i)) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
      intro x
      calc
        c + ∑ i, r i * x i =
            (-∑ i, r i * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) + ∑ i, r i * x i := by
              rfl
        _ = (∑ i, r i * x i) - ∑ i, r i * xbar i - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
              ring
        _ = (∑ i, r i * (x i - xbar i)) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) := by
              simp [hsum x]
    have hset :
        ((fun x : Fin n → ℝ =>
              (∑ i, r i * (x i - xbar i)) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) ''
            standardSimplex ℝ (Fin n)) =
          ((fun x : Fin n → ℝ => c + ∑ i, r i * x i) '' standardSimplex ℝ (Fin n)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        exact hrewrite x
      · rintro ⟨x, hx, rfl⟩
        refine ⟨x, hx, ?_⟩
        exact (hrewrite x).symm
    have hbd :
        BddBelow ((fun x : Fin n → ℝ => ∑ i, r i * x i) '' standardSimplex ℝ (Fin n)) := by
      refine ⟨sInf (r '' (Set.univ : Set (Fin n))), ?_⟩
      intro y hy
      rcases hy with ⟨x, hx, rfl⟩
      have hle := ReasLib.Analysis.Convex.sInf_range_le_weighted_sum r x hx
      simpa using hle
    have hne : ((fun x : Fin n → ℝ => ∑ i, r i * x i) '' standardSimplex ℝ (Fin n)).Nonempty := by
      refine ⟨∑ i, r i * xbar i, ?_⟩
      exact ⟨xbar, hxbar, rfl⟩
    have hshift :
        sInf ((fun x : Fin n → ℝ => c + ∑ i, r i * x i) '' standardSimplex ℝ (Fin n)) =
          c + sInf ((fun x : Fin n → ℝ => ∑ i, r i * x i) '' standardSimplex ℝ (Fin n)) := by
      simpa only [Set.image_image, Function.comp_def, OrderIso.addLeft_apply] using
        ((OrderIso.addLeft c).map_csInf' hne hbd).symm
    calc
      sInf
          ((fun x : Fin n → ℝ =>
                (∑ i, r i * (x i - xbar i)) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) ''
            standardSimplex ℝ (Fin n))
          = sInf ((fun x : Fin n → ℝ => c + ∑ i, r i * x i) '' standardSimplex ℝ (Fin n)) := by
              rw [hset]
      _ = c + sInf ((fun x : Fin n → ℝ => ∑ i, r i * x i) '' standardSimplex ℝ (Fin n)) := hshift
      _ = c + sInf ((fun i => r i) '' (Set.univ : Set (Fin n))) := by
            simpa using (ReasLib.Analysis.Convex.sInf_stdSimplex_weighted_sum r)
      _ =
          (-∑ i, (gbar i + s i) * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) +
            sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n))) := by
            simp [c, r, sub_eq_add_neg, add_comm]
  have himage :
      ((fun s : Fin n → ℝ =>
            sInf
              ((fun x : Fin n → ℝ =>
                    (∑ i, (gbar i + s i) * (x i - xbar i)) -
                      (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) '' standardSimplex ℝ (Fin n))) ''
          (Set.univ : Set (Fin n → ℝ))) =
        ((fun s : Fin n → ℝ =>
              (-∑ i, (gbar i + s i) * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) +
                sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n)))) ''
          (Set.univ : Set (Fin n → ℝ))) := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by simpa [Set.image_univ] using (hpoint s).symm⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by simpa [Set.image_univ] using (hpoint s)⟩
  calc
    simplexL1ProxValue n xbar gbar L =
        sSup
          ((fun s : Fin n → ℝ =>
                sInf
                  ((fun x : Fin n → ℝ =>
                        (∑ i, (gbar i + s i) * (x i - xbar i)) -
                          (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ)) '' standardSimplex ℝ (Fin n))) ''
            (Set.univ : Set (Fin n → ℝ))) := hswap'
    _ =
        sSup
          ((fun s : Fin n → ℝ =>
                (-∑ i, (gbar i + s i) * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) +
                  sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n)))) ''
            (Set.univ : Set (Fin n → ℝ))) := by
              rw [himage]

/-- Normalization on a finite index set yields a zero coordinate. -/
private lemma exists_zero_coord_of_sInf_eq_zero (n : ℕ) (gbar : Fin n → ℝ) (hn : 0 < n)
    (hmin : sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) = 0) :
    ∃ i0, gbar i0 = 0 := by
  classical
  let S : Set ℝ := (fun i => gbar i) '' (Set.univ : Set (Fin n))
  have hfin : S.Finite := (Set.finite_univ.image fun i => gbar i)
  have hne : S.Nonempty := by
    refine ⟨gbar ⟨0, hn⟩, ?_⟩
    exact ⟨⟨0, hn⟩, by simp, rfl⟩
  have hmem : (sInf S) ∈ S := Set.Nonempty.csInf_mem hne hfin
  have hmin' : sInf S = 0 := by
    simpa [S] using hmin
  have hmem' : (0 : ℝ) ∈ S := by
    simpa [hmin'] using hmem
  rcases hmem' with ⟨i0, hi0, hgi0⟩
  exact ⟨i0, by simpa using hgi0⟩

/-- Normalization implies nonnegativity of all coordinates. -/
private lemma coord_nonneg_of_sInf_eq_zero (n : ℕ) (gbar : Fin n → ℝ)
    (hmin : sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) = 0) :
    ∀ i, 0 ≤ gbar i := by
  intro i
  have hmem : gbar i ∈ ((fun i => gbar i) '' (Set.univ : Set (Fin n))) := by
    exact ⟨i, by simp, rfl⟩
  have hbdd : BddBelow ((fun i => gbar i) '' (Set.univ : Set (Fin n))) := by
    exact (Set.finite_univ.image fun i => gbar i).bddBelow
  have hle : sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) ≤ gbar i :=
    csInf_le hbdd hmem
  have hmin' : sInf (Set.range fun i => gbar i) = 0 := by
    simpa using hmin
  simpa [hmin'] using hle

/-- Shifting inside a `max` yields a positive-part expression. -/
private lemma max_sub_left_eq_posPart (a b : ℝ) : max a b - a = max (b - a) 0 := by
  by_cases h : a ≤ b
  · have hb : max a b = b := max_eq_right h
    have hba : 0 ≤ b - a := by linarith
    simp [hb, hba]
  · have h' : b ≤ a := le_of_not_ge h
    have hb : max a b = a := max_eq_left h'
    have hba : b - a ≤ 0 := by linarith
    have hmax : max (b - a) 0 = 0 := max_eq_right hba
    simp [hb, hmax]

/-- If `λ ≤ τ`, the shifted `max` dominates the `2τ` truncation. -/
private lemma truncation_le_max_sub (lam τ g : ℝ) (hlam : lam ≤ τ) :
    max lam (g - τ) - lam ≥ max (g - (2 : ℝ) * τ) 0 := by
  have hle : g - (2 : ℝ) * τ ≤ g - τ - lam := by linarith [hlam]
  have hmax : max (g - (2 : ℝ) * τ) 0 ≤ max (g - τ - lam) 0 :=
    max_le_max hle le_rfl
  have hrewrite : max lam (g - τ) - lam = max (g - τ - lam) 0 := by
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (max_sub_left_eq_posPart lam (g - τ))
  simpa [hrewrite] using hmax

/-- The dual objective bounds the `τ`-reduced expression. -/
private lemma simplexL1Dual_truncation_le (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hn : 0 < n) (hxbar : xbar ∈ standardSimplex ℝ (Fin n))
    (hmin : sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) = 0) (s : Fin n → ℝ) :
    (∑ i, s i * xbar i) + (1 / (2 * L)) * ‖s - gbar‖ ^ (2 : ℕ) -
        sInf ((fun i => s i) '' (Set.univ : Set (Fin n))) ≥
      (∑ i, xbar i * max (gbar i - (2 : ℝ) * ‖s - gbar‖) 0) +
        (‖s - gbar‖ ^ (2 : ℕ)) / (2 * L) := by
  classical
  set τ : ℝ := ‖s - gbar‖ with hτdef
  set lam : ℝ := sInf ((fun i => s i) '' (Set.univ : Set (Fin n))) with hlamdef
  have hbdd_s : BddBelow ((fun i => s i) '' (Set.univ : Set (Fin n))) := by
    exact (Set.finite_univ.image fun i => s i).bddBelow
  have hτ : 0 ≤ τ := by exact norm_nonneg _
  have hxbar_nonneg : ∀ i, 0 ≤ xbar i := hxbar.1
  have hsum_le :
      ∑ i, xbar i * max lam (gbar i - τ) ≤ ∑ i, xbar i * s i := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hlam_i : lam ≤ s i := csInf_le hbdd_s ⟨i, by simp, rfl⟩
    have hnorm_i : |s i - gbar i| ≤ τ := by
      simpa [τ] using (norm_le_pi_norm (f := s - gbar) i)
    have hdiff : gbar i - τ ≤ s i := by
      have hle := (abs_le.mp hnorm_i).1
      linarith
    have hmax_le : max lam (gbar i - τ) ≤ s i := max_le_iff.mpr ⟨hlam_i, hdiff⟩
    exact mul_le_mul_of_nonneg_left hmax_le (hxbar_nonneg i)
  have hsum_ge :
      ∑ i, s i * xbar i ≥ ∑ i, xbar i * max lam (gbar i - τ) := by
    simpa [mul_comm] using hsum_le
  rcases exists_zero_coord_of_sInf_eq_zero (n := n) (gbar := gbar) hn hmin with ⟨i0, hi0⟩
  have hlam_le : lam ≤ s i0 := csInf_le hbdd_s ⟨i0, by simp, rfl⟩
  have hnorm0 : |s i0 - gbar i0| ≤ τ := by
    simpa [τ] using (norm_le_pi_norm (f := s - gbar) i0)
  have hlam_leτ : lam ≤ τ := by
    have hsi0_le : s i0 ≤ |s i0| := le_abs_self _
    have habs : |s i0| ≤ τ := by simpa [hi0] using hnorm0
    exact le_trans hlam_le (hsi0_le.trans habs)
  have hsum_shift :
      ∑ i, xbar i * max lam (gbar i - τ) - lam =
        ∑ i, xbar i * (max lam (gbar i - τ) - lam) := by
    calc
      ∑ i, xbar i * max lam (gbar i - τ) - lam
          = ∑ i, xbar i * max lam (gbar i - τ) - lam * ∑ i, xbar i := by
              simp [hxbar.2]
      _ = ∑ i, xbar i * max lam (gbar i - τ) - ∑ i, xbar i * lam := by
              have hmul :
                  lam * ∑ i, xbar i = ∑ i, xbar i * lam := by
                calc
                  lam * ∑ i, xbar i = ∑ i, lam * xbar i := by
                    simp [Finset.mul_sum]
                  _ = ∑ i, xbar i * lam := by
                    simp [mul_comm]
              simp [hmul]
      _ = ∑ i, (xbar i * max lam (gbar i - τ) - xbar i * lam) := by
            simp [Finset.sum_sub_distrib]
      _ = ∑ i, xbar i * (max lam (gbar i - τ) - lam) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
  have hsum_le' :
      ∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0 ≤
        ∑ i, xbar i * (max lam (gbar i - τ) - lam) := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hmax :
        max (gbar i - (2 : ℝ) * τ) 0 ≤ max lam (gbar i - τ) - lam := by
      exact (truncation_le_max_sub (lam := lam) (τ := τ) (g := gbar i) hlam_leτ)
    exact mul_le_mul_of_nonneg_left hmax (hxbar_nonneg i)
  have hsum_ge' :
      ∑ i, xbar i * max lam (gbar i - τ) - lam ≥
        ∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0 := by
    have hsum_le'' :
        ∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0 ≤
          ∑ i, xbar i * max lam (gbar i - τ) - lam := by
      simpa [hsum_shift] using hsum_le'
    exact hsum_le''
  have hmain :
      (∑ i, s i * xbar i) + (1 / (2 * L)) * τ ^ (2 : ℕ) - lam ≥
        (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) + (1 / (2 * L)) * τ ^ (2 : ℕ) := by
    calc
      (∑ i, s i * xbar i) + (1 / (2 * L)) * τ ^ (2 : ℕ) - lam
          ≥ (∑ i, xbar i * max lam (gbar i - τ)) + (1 / (2 * L)) * τ ^ (2 : ℕ) - lam := by
              linarith [hsum_ge]
      _ ≥ (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) + (1 / (2 * L)) * τ ^ (2 : ℕ) := by
            linarith [hsum_ge']
  simpa [hτdef, hlamdef, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmain

/-- For each nonnegative threshold, coordinatewise truncation realizes the scalar objective. -/
private lemma exists_simplexL1Dual_eq_truncation (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hn : 0 < n) (hxbar : xbar ∈ standardSimplex ℝ (Fin n))
    (hmin : sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) = 0) :
    ∀ {τ : ℝ}, 0 ≤ τ →
      ∃ s : Fin n → ℝ,
        (∑ i, s i * xbar i) + (1 / (2 * L)) * ‖s - gbar‖ ^ (2 : ℕ) -
            sInf ((fun i => s i) '' (Set.univ : Set (Fin n))) =
          (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) + (τ ^ (2 : ℕ)) / (2 * L) := by
  classical
  intro τ hτ
  rcases exists_zero_coord_of_sInf_eq_zero (n := n) (gbar := gbar) hn hmin with ⟨i0, hi0⟩
  let sτ : Fin n → ℝ := fun i => max τ (gbar i - τ)
  have hxbar_nonneg : ∀ i, 0 ≤ xbar i := hxbar.1
  have hnorm_le : ‖sτ - gbar‖ ≤ τ := by
    refine (pi_norm_le_iff_of_nonneg hτ).2 ?_
    intro i
    by_cases hgi : gbar i ≤ (2 : ℝ) * τ
    · have hmax : sτ i = τ := by
        have : gbar i - τ ≤ τ := by linarith
        simp [sτ, max_eq_left this]
      have hnonneg : 0 ≤ gbar i := coord_nonneg_of_sInf_eq_zero (n := n) (gbar := gbar) hmin i
      have hbound : |τ - gbar i| ≤ τ := by
        refine (abs_le.mpr ?_)
        constructor <;> linarith
      simpa [sτ, hmax] using hbound
    · have hmax : sτ i = gbar i - τ := by
        have : τ ≤ gbar i - τ := by linarith
        simp [sτ, max_eq_right this]
      have habs : |sτ i - gbar i| = τ := by
        calc
          |sτ i - gbar i| = |(gbar i - τ) - gbar i| := by
            simp [sτ, hmax]
          _ = |-τ| := by
            have hdiff : (gbar i - τ) - gbar i = -τ := by ring
            simp [hdiff]
          _ = |τ| := by simp
          _ = τ := by simp [abs_of_nonneg hτ]
      simpa using (le_of_eq habs)
  have hnorm_ge : τ ≤ ‖sτ - gbar‖ := by
    have hcoord : |sτ i0 - gbar i0| = τ := by
      have hmax : sτ i0 = τ := by
        have : gbar i0 - τ ≤ τ := by linarith [hτ, hi0]
        simp [sτ, max_eq_left this]
      simp [hmax, hi0, abs_of_nonneg hτ]
    have hle : |sτ i0 - gbar i0| ≤ ‖sτ - gbar‖ := by
      simpa using (norm_le_pi_norm (f := sτ - gbar) i0)
    simpa [hcoord] using hle
  have hnorm : ‖sτ - gbar‖ = τ := le_antisymm hnorm_le hnorm_ge
  have hbdd_sτ : BddBelow ((fun i => sτ i) '' (Set.univ : Set (Fin n))) := by
    exact (Set.finite_univ.image fun i => sτ i).bddBelow
  have hInf_le : sInf ((fun i => sτ i) '' (Set.univ : Set (Fin n))) ≤ τ := by
    have hmem : sτ i0 ∈ ((fun i => sτ i) '' (Set.univ : Set (Fin n))) := by
      exact ⟨i0, by simp, rfl⟩
    have hle : sInf ((fun i => sτ i) '' (Set.univ : Set (Fin n))) ≤ sτ i0 :=
      csInf_le hbdd_sτ hmem
    have hval : sτ i0 = τ := by
      have : gbar i0 - τ ≤ τ := by linarith [hτ, hi0]
      simp [sτ, max_eq_left this]
    simpa [hval] using hle
  have hInf_ge : τ ≤ sInf ((fun i => sτ i) '' (Set.univ : Set (Fin n))) := by
    have hbound : ∀ y ∈ ((fun i => sτ i) '' (Set.univ : Set (Fin n))), τ ≤ y := by
      intro y hy
      rcases hy with ⟨i, hi, rfl⟩
      exact le_max_left _ _
    have hne : ((fun i => sτ i) '' (Set.univ : Set (Fin n))).Nonempty := by
      exact ⟨sτ i0, ⟨i0, by simp, rfl⟩⟩
    exact le_csInf hne hbound
  have hInf : sInf ((fun i => sτ i) '' (Set.univ : Set (Fin n))) = τ :=
    le_antisymm hInf_le hInf_ge
  have hInf' : sInf (Set.range fun i => sτ i) = τ := by
    simpa using hInf
  have hsum_shift :
      ∑ i, sτ i * xbar i - τ = ∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0 := by
    calc
      ∑ i, sτ i * xbar i - τ
          = ∑ i, xbar i * sτ i - τ := by
              simp [mul_comm]
      _ = ∑ i, xbar i * sτ i - τ * ∑ i, xbar i := by
            simp [hxbar.2]
      _ = ∑ i, xbar i * sτ i - ∑ i, xbar i * τ := by
            have hmul :
                τ * ∑ i, xbar i = ∑ i, xbar i * τ := by
              simp [Finset.mul_sum, mul_comm]
            simp [hmul]
      _ = ∑ i, (xbar i * sτ i - xbar i * τ) := by
            simp [Finset.sum_sub_distrib]
      _ = ∑ i, xbar i * (sτ i - τ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = ∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hrewrite :
                sτ i - τ = max (gbar i - (2 : ℝ) * τ) 0 := by
              have htmp : max τ (gbar i - τ) - τ = max (gbar i - (2 : ℝ) * τ) 0 := by
                have htmp' : max τ (gbar i - τ) - τ = max ((gbar i - τ) - τ) 0 := by
                  simpa using (max_sub_left_eq_posPart τ (gbar i - τ))
                calc
                  max τ (gbar i - τ) - τ = max ((gbar i - τ) - τ) 0 := htmp'
                  _ = max (gbar i - (2 : ℝ) * τ) 0 := by ring_nf
              simp [sτ, htmp]
            simp [hrewrite]
  refine ⟨sτ, ?_⟩
  calc
    (∑ i, sτ i * xbar i) + (1 / (2 * L)) * ‖sτ - gbar‖ ^ (2 : ℕ) -
        sInf ((fun i => sτ i) '' (Set.univ : Set (Fin n)))
        = (∑ i, sτ i * xbar i) + (1 / (2 * L)) * τ ^ (2 : ℕ) - τ := by
            simp [hnorm, hInf']
    _ = (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) + (1 / (2 * L)) * τ ^ (2 : ℕ) := by
          linarith [hsum_shift]
    _ = (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) + (τ ^ (2 : ℕ)) / (2 * L) := by
          ring

/-- The infimum of the normalized vector objective equals the scalar positive-part infimum. -/
private lemma simplexL1Dual_inf_eq_scalarInf (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hxbar : xbar ∈ standardSimplex ℝ (Fin n))
    (hmin : sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) = 0) (hL : 0 < L) :
    sInf
        ((fun s : Fin n → ℝ =>
              (∑ i, s i * xbar i) + (1 / (2 * L)) * ‖s - gbar‖ ^ (2 : ℕ) -
                sInf ((fun i => s i) '' (Set.univ : Set (Fin n)))) ''
          (Set.univ : Set (Fin n → ℝ))) =
      sInf
        ((fun τ : ℝ =>
            (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) +
              (τ ^ (2 : ℕ)) / (2 * L)) '' Set.Ici (0 : ℝ)) := by
  classical
  have hn : 0 < n := by
    by_contra hzero
    have hzero' : n = 0 := Nat.eq_zero_of_not_pos hzero
    subst hzero'
    have hsimplex0 : (standardSimplex ℝ (Fin 0) : Set (Fin 0 → ℝ)) = ∅ := by
      exact standardSimplex_of_isEmpty_index ℝ (Fin 0)
    have : False := by
      simp [hsimplex0] at hxbar
    exact this
  let Φ : (Fin n → ℝ) → ℝ := fun s =>
    (∑ i, s i * xbar i) + (1 / (2 * L)) * ‖s - gbar‖ ^ (2 : ℕ) -
      sInf ((fun i => s i) '' (Set.univ : Set (Fin n)))
  let Ψ : ℝ → ℝ := fun τ =>
    (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) + (τ ^ (2 : ℕ)) / (2 * L)
  have hne_left : (Φ '' (Set.univ : Set (Fin n → ℝ))).Nonempty := by
    refine ⟨Φ 0, ⟨0, by simp, rfl⟩⟩
  have hne_right : (Ψ '' Set.Ici (0 : ℝ)).Nonempty := by
    refine ⟨Ψ 0, ?_⟩
    exact ⟨0, by simp, rfl⟩
  have hbd_right : BddBelow (Ψ '' Set.Ici (0 : ℝ)) := by
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨τ, hτ, rfl⟩
    have hxbar_nonneg : ∀ i, 0 ≤ xbar i := hxbar.1
    have hsum_nonneg :
        0 ≤ ∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0 := by
      refine Finset.sum_nonneg ?_
      intro i hi
      have hmax_nonneg : 0 ≤ max (gbar i - (2 : ℝ) * τ) 0 := by
        exact le_max_right _ _
      exact mul_nonneg (hxbar_nonneg i) hmax_nonneg
    have hquad_nonneg : 0 ≤ (τ ^ (2 : ℕ)) / (2 * L) := by
      have hτsq : 0 ≤ τ ^ (2 : ℕ) := by
        simpa using pow_two_nonneg τ
      have hden : 0 ≤ 2 * L := by linarith [hL]
      exact div_nonneg hτsq hden
    linarith
  have hlower : ∀ s : Fin n → ℝ, sInf (Ψ '' Set.Ici (0 : ℝ)) ≤ Φ s := by
    intro s
    let τ : ℝ := ‖s - gbar‖
    have hτ : 0 ≤ τ := by exact norm_nonneg _
    have hbound :
        Φ s ≥ Ψ τ := by
      simpa [Φ, Ψ, τ] using
        (simplexL1Dual_truncation_le (n := n) (xbar := xbar)
          (gbar := gbar) (L := L) hn hxbar hmin s)
    have hmem : Ψ τ ∈ (Ψ '' Set.Ici (0 : ℝ)) := by
      exact ⟨τ, hτ, rfl⟩
    have hle : sInf (Ψ '' Set.Ici (0 : ℝ)) ≤ Ψ τ := csInf_le hbd_right hmem
    linarith
  have hbd_left : BddBelow (Φ '' (Set.univ : Set (Fin n → ℝ))) := by
    refine ⟨sInf (Ψ '' Set.Ici (0 : ℝ)), ?_⟩
    intro y hy
    rcases hy with ⟨s, hs, rfl⟩
    exact hlower s
  have hle_right : sInf (Ψ '' Set.Ici (0 : ℝ)) ≤ sInf (Φ '' (Set.univ : Set (Fin n → ℝ))) := by
    refine le_csInf hne_left ?_
    intro y hy
    rcases hy with ⟨s, hs, rfl⟩
    exact hlower s
  have hupper :
      ∀ τ ∈ Set.Ici (0 : ℝ),
        sInf (Φ '' (Set.univ : Set (Fin n → ℝ))) ≤ Ψ τ := by
    intro τ hτ
    rcases
        exists_simplexL1Dual_eq_truncation (n := n) (xbar := xbar) (gbar := gbar)
          (L := L) hn hxbar hmin (τ := τ) hτ with ⟨s, hs⟩
    have hs' : Φ s = Ψ τ := by
      simpa [Φ, Ψ] using hs
    have hmem : Φ s ∈ (Φ '' (Set.univ : Set (Fin n → ℝ))) := by
      exact ⟨s, by simp, rfl⟩
    have hle : sInf (Φ '' (Set.univ : Set (Fin n → ℝ))) ≤ Φ s := csInf_le hbd_left hmem
    have hle' : sInf (Φ '' (Set.univ : Set (Fin n → ℝ))) ≤ Ψ τ := by
      exact le_trans hle (le_of_eq hs')
    simpa [Φ, Ψ] using hle'
  have hle_left :
      sInf (Φ '' (Set.univ : Set (Fin n → ℝ))) ≤ sInf (Ψ '' Set.Ici (0 : ℝ)) := by
    refine le_csInf hne_right ?_
    intro y hy
    rcases hy with ⟨τ, hτ, rfl⟩
    exact hupper τ hτ
  exact le_antisymm hle_left hle_right

/-- Negating the vector supremum yields the scalar positive-part infimum. -/
private lemma simplexL1Dual_negSup_eq_scalarInf (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hxbar : xbar ∈ standardSimplex ℝ (Fin n))
    (hmin : sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) = 0) (hL : 0 < L) :
    - sSup
          ((fun s : Fin n → ℝ =>
                (-∑ i, (gbar i + s i) * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) +
                  sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n)))) ''
            (Set.univ : Set (Fin n → ℝ))) =
      sInf
        ((fun τ : ℝ =>
            (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) +
              (τ ^ (2 : ℕ)) / (2 * L)) '' Set.Ici (0 : ℝ)) := by
  classical
  let Φ : (Fin n → ℝ) → ℝ := fun s =>
    (-∑ i, (gbar i + s i) * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) +
      sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n)))
  have hneg :
      - sSup ((fun s => Φ s) '' (Set.univ : Set (Fin n → ℝ))) =
        sInf ((fun s => -Φ s) '' (Set.univ : Set (Fin n → ℝ))) := by
    have h := Real.sInf_neg (Φ '' (Set.univ : Set (Fin n → ℝ)))
    rw [← Set.image_neg_eq_neg, Set.image_image] at h
    exact h.symm
  have hrewrite :
      sInf ((fun s => -Φ s) '' (Set.univ : Set (Fin n → ℝ))) =
        sInf
          ((fun t : Fin n → ℝ =>
                (∑ i, t i * xbar i) + (1 / (2 * L)) * ‖t - gbar‖ ^ (2 : ℕ) -
                  sInf ((fun i => t i) '' (Set.univ : Set (Fin n)))) ''
            (Set.univ : Set (Fin n → ℝ))) := by
    have himage :
        ((fun s => -Φ s) '' (Set.univ : Set (Fin n → ℝ))) =
          ((fun t : Fin n → ℝ =>
                (∑ i, t i * xbar i) + (1 / (2 * L)) * ‖t - gbar‖ ^ (2 : ℕ) -
                  sInf ((fun i => t i) '' (Set.univ : Set (Fin n)))) ''
            (Set.univ : Set (Fin n → ℝ))) := by
      ext y
      constructor
      · rintro ⟨s, hs, rfl⟩
        refine ⟨fun i => gbar i + s i, by simp, ?_⟩
        have hsub : (fun i => gbar i + s i) - gbar = s := by
          funext i
          simp [Pi.sub_apply]
        change
            (∑ i, (gbar i + s i) * xbar i) + (1 / (2 * L)) * ‖(fun i => gbar i + s i) - gbar‖ ^
                  (2 : ℕ) -
                sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n))) =
              -Φ s
        rw [hsub]
        simp [Φ, sub_eq_add_neg]
        ring_nf
      · rintro ⟨t, ht, rfl⟩
        refine ⟨fun i => t i - gbar i, by simp, ?_⟩
        change
          -((-∑ i, (gbar + (t - gbar)) i * xbar i) -
              (1 / (2 * L)) * ‖t - gbar‖ ^ (2 : ℕ) +
              sInf ((gbar + (t - gbar)) '' Set.univ)) =
            (∑ i, t i * xbar i) + (1 / (2 * L)) * ‖t - gbar‖ ^ (2 : ℕ) -
              sInf (t '' Set.univ)
        rw [show gbar + (t - gbar) = t by abel]
        ring
    simp [himage]
  have hcore :=
    simplexL1Dual_inf_eq_scalarInf (n := n) (xbar := xbar) (gbar := gbar)
      (L := L) (hxbar := hxbar) (hmin := hmin) (hL := hL)
  calc
    - sSup
        ((fun s : Fin n → ℝ =>
              (-∑ i, (gbar i + s i) * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) +
                sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n)))) ''
          (Set.univ : Set (Fin n → ℝ))) =
        - sSup ((fun s => Φ s) '' (Set.univ : Set (Fin n → ℝ))) := by
          simp [Φ]
    _ =
        sInf ((fun s => -Φ s) '' (Set.univ : Set (Fin n → ℝ))) := hneg
    _ =
        sInf
          ((fun t : Fin n → ℝ =>
                (∑ i, t i * xbar i) + (1 / (2 * L)) * ‖t - gbar‖ ^ (2 : ℕ) -
                  sInf ((fun i => t i) '' (Set.univ : Set (Fin n)))) ''
            (Set.univ : Set (Fin n → ℝ))) := hrewrite
    _ =
        sInf
          ((fun τ : ℝ =>
              (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) +
                (τ ^ (2 : ℕ)) / (2 * L)) '' Set.Ici (0 : ℝ)) := hcore

/-- For a feasible base point, positive scale and coefficients with infimum zero, the
negative ℓ¹-quadratic proximal value is the infimum of the scalar positive-part objective over
τ ≥ 0. -/
theorem simplexL1ProxValue_neg_eq_scalarInf (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hxbar : xbar ∈ standardSimplex ℝ (Fin n))
    (hmin : sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) = 0) (hL : 0 < L) :
    - simplexL1ProxValue n xbar gbar L =
      sInf
        ((fun τ : ℝ =>
            (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) +
              (τ ^ (2 : ℕ)) / (2 * L)) '' Set.Ici (0 : ℝ)) := by
  classical
  have hdual :=
    simplexL1ProxValue_eq_dualSup (n := n) (xbar := xbar) (gbar := gbar) (L := L)
      hxbar hL
  calc
    - simplexL1ProxValue n xbar gbar L =
        - sSup
            ((fun s : Fin n → ℝ =>
                  (-∑ i, (gbar i + s i) * xbar i) - (1 / (2 * L)) * ‖s‖ ^ (2 : ℕ) +
                    sInf ((fun i => gbar i + s i) '' (Set.univ : Set (Fin n)))) ''
              (Set.univ : Set (Fin n → ℝ))) := by
        simp [hdual]
    _ =
        sInf
          ((fun τ : ℝ =>
              (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) +
                (τ ^ (2 : ℕ)) / (2 * L)) '' Set.Ici (0 : ℝ)) := by
        have hreduce :=
          simplexL1Dual_negSup_eq_scalarInf (n := n) (xbar := xbar) (gbar := gbar)
            (L := L) (hxbar := hxbar) (hmin := hmin) (hL := hL)
        simpa [Set.image_univ] using hreduce

/-- For a feasible base point, positive scale and coefficients with infimum zero, the
scalar positive-part objective on τ ≥ 0 attains the negative ℓ¹-quadratic proximal value. -/
theorem simplexL1ProxValue_neg_isLeast (n : ℕ) (xbar gbar : Fin n → ℝ) (L : ℝ)
    (hxbar : xbar ∈ standardSimplex ℝ (Fin n))
    (hmin : sInf ((fun i => gbar i) '' (Set.univ : Set (Fin n))) = 0) (hL : 0 < L) :
    IsLeast
      ((fun τ : ℝ =>
          (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) +
            τ ^ (2 : ℕ) / (2 * L)) '' Set.Ici (0 : ℝ))
      (-simplexL1ProxValue n xbar gbar L) := by
  let ψ : ℝ → ℝ := fun τ =>
    (∑ i, xbar i * max (gbar i - (2 : ℝ) * τ) 0) + τ ^ (2 : ℕ) / (2 * L)
  let T : ℝ := ∑ i, |gbar i|
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => abs_nonneg (gbar i)
  have hψ : Continuous ψ := by
    unfold ψ
    fun_prop
  obtain ⟨τ₀, hτ₀, hleast⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT) hψ.continuousOn
  have htail (τ : ℝ) (hτ : T ≤ τ) : ψ τ = τ ^ (2 : ℕ) / (2 * L) := by
    have htrunc (i : Fin n) : max (gbar i - 2 * τ) 0 = 0 := by
      have hi : gbar i ≤ T := (le_abs_self _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (gbar j)) (Finset.mem_univ i))
      exact max_eq_right (by linarith)
    simp [ψ, htrunc]
  have hvalue : IsLeast (ψ '' Set.Ici (0 : ℝ)) (ψ τ₀) := by
    refine ⟨⟨τ₀, hτ₀.1, rfl⟩, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    change 0 ≤ τ at hτ
    by_cases hle : τ ≤ T
    · exact hleast ⟨hτ, hle⟩
    · have hge : T ≤ τ := le_of_not_ge hle
      calc
        ψ τ₀ ≤ ψ T := hleast ⟨hT, le_rfl⟩
        _ ≤ ψ τ := by
          rw [htail T le_rfl, htail τ hge]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hT hge _) (by linarith)
  rw [simplexL1ProxValue_neg_eq_scalarInf n xbar gbar L hxbar hmin hL]
  change IsLeast (ψ '' Set.Ici (0 : ℝ)) (sInf (ψ '' Set.Ici (0 : ℝ)))
  rw [hvalue.csInf_eq]
  exact hvalue

end Optimization
