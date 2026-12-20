/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import ReasLib.Analysis.Convex.RecessionCone.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperbolic sublevels and an infinite Helly counterexample

The two planar profiles `√(x₀² + 1) - x₁` and `√(x₁² + 1) - x₀` have
disjoint zero sublevels with a common diagonal recession direction. Their
positive sublevels are closed and convex. Every finite subfamily intersects,
while the full intersection is empty. The module also refutes a universal
zero-infimum claim for nonnegative combinations of the profiles, since the
first profile alone is unbounded below along the vertical ray.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 21.
-/

@[expose] public section

namespace ReasLib.Analysis.Convex.HyperbolicSublevels

/-- The convex planar profile `√(x₀² + 1) - x₁`. -/
noncomputable def firstProfile (x : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (x 0 ^ 2 + 1) - x 1

/-- The convex planar profile `√(x₁² + 1) - x₀` with the coordinates exchanged. -/
noncomputable def secondProfile (x : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (x 1 ^ 2 + 1) - x 0

/-- The zero sublevel set of the first convex planar profile. -/
def firstZeroSublevel : Set (Fin 2 → ℝ) :=
  {x | firstProfile x ≤ 0}

/-- The zero sublevel set of the second convex planar profile. -/
def secondZeroSublevel : Set (Fin 2 → ℝ) :=
  {x | secondProfile x ≤ 0}

/-- On the vertical ray `t ↦ ![0, t]`, the first profile is `1 - t`. -/
private lemma firstProfile_vertical (t : ℝ) :
    firstProfile (![0, t]) = 1 - t := by
  -- Unfold `f₁` and simplify each coordinate of `![0, t]`.
  unfold firstProfile
  simp [pow_two]

/-- The first profile takes a value strictly below any prescribed real threshold. -/
private lemma exists_firstProfile_lt (m : ℝ) :
    ∃ y ∈ Set.range (fun x : Fin 2 → ℝ => firstProfile x), y < m := by
  -- Route correction: use an explicit ray witness instead of abstract lower-bound search.
  refine ⟨firstProfile (![0, |m| + 2]), ?_, ?_⟩
  · exact ⟨![0, |m| + 2], rfl⟩
  · -- Evaluate `f₁` on the chosen ray point and compare with `m`.
    have hEval : firstProfile (![0, |m| + 2]) = 1 - (|m| + 2) := by
      simpa using firstProfile_vertical (|m| + 2)
    have hNegAbsLe : -|m| ≤ m := by
      simpa using (neg_abs_le m)
    have hStrict : 1 - (|m| + 2) < m := by
      linarith
    simpa [hEval] using hStrict

/-- The range of the first profile is unbounded below. -/
private lemma not_bddBelow_firstProfile_range :
    ¬ BddBelow (Set.range (fun x : Fin 2 → ℝ => firstProfile x)) := by
  intro hBddBelow
  rcases hBddBelow with ⟨m, hm⟩
  -- Pull a value in `range f₁` strictly below the claimed lower bound and contradict it.
  rcases exists_firstProfile_lt m with ⟨y, hyMem, hyLt⟩
  have hLower : m ≤ y := hm hyMem
  linarith

/-- The multiplier pair `(1, 0)` gives the first profile pointwise. -/
private lemma one_zero_combination :
    (fun x : Fin 2 → ℝ => (1 : ℝ) * firstProfile x + (0 : ℝ) * secondProfile x) =
      (fun x : Fin 2 → ℝ => firstProfile x) := by
  -- Route correction: normalize the problematic specialization into the exact `range f₁` form.
  funext x
  simp

/-- Boundedness below with infimum zero for all nonnegative multipliers would imply
boundedness below of the first profile by taking the pair `(1, 0)`. -/
private lemma bddBelow_firstProfile_of_all_multipliers
    (hUniversal : ∀ lambda1 lambda2 : ℝ, 0 ≤ lambda1 → 0 ≤ lambda2 →
      BddBelow
          (Set.range
            (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) ∧
        sInf
            (Set.range
              (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) = 0) :
    BddBelow (Set.range (fun x : Fin 2 → ℝ => firstProfile x)) := by
  -- Specialize at the nonnegative pair `(lambda1, lambda2) = (1, 0)`.
  have hOneNonneg : (0 : ℝ) ≤ 1 := by norm_num
  have hZeroNonneg : (0 : ℝ) ≤ 0 := by norm_num
  have hSpecialized :
      BddBelow
          (Set.range
            (fun x : Fin 2 → ℝ => (1 : ℝ) * firstProfile x + (0 : ℝ) * secondProfile x)) ∧
        sInf
            (Set.range
              (fun x : Fin 2 → ℝ => (1 : ℝ) * firstProfile x + (0 : ℝ) * secondProfile x)) = 0 :=
    hUniversal 1 0 hOneNonneg hZeroNonneg
  -- Rewrite the specialized objective into the exact `f₁` form.
  simpa [one_zero_combination] using hSpecialized.1

/-- The profile combination with multipliers `(1, 0)` is unbounded below. -/
private lemma not_bddBelow_one_zero_combination :
    ¬ BddBelow
      (Set.range
        (fun x : Fin 2 → ℝ => (1 : ℝ) * firstProfile x + (0 : ℝ) * secondProfile x)) := by
  -- After rewriting, the claim is exactly the known unbounded-below fact for `range f₁`.
  simpa [one_zero_combination] using
    not_bddBelow_firstProfile_range

/-- For multipliers `(1, 0)`, boundedness below and infimum zero cannot hold
simultaneously. -/
private lemma not_zero_infimum_one_zero_combination :
    ¬ (BddBelow
          (Set.range
            (fun x : Fin 2 → ℝ => (1 : ℝ) * firstProfile x + (0 : ℝ) * secondProfile x)) ∧
        sInf
            (Set.range
              (fun x : Fin 2 → ℝ => (1 : ℝ) * firstProfile x + (0 : ℝ) * secondProfile x)) = 0) := by
  intro hSpecializedPair
  -- The contradiction is immediate from the first component.
  exact not_bddBelow_one_zero_combination hSpecializedPair.1

/-- Boundedness below and infimum zero cannot hold for every nonnegative
multiplier pair. -/
private lemma not_zero_infimum_all_multipliers :
    ¬ (∀ lambda1 lambda2 : ℝ, 0 ≤ lambda1 → 0 ≤ lambda2 →
      BddBelow
          (Set.range
            (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) ∧
        sInf
            (Set.range
              (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) = 0) := by
  intro hUniversal
  -- Route correction: specialize directly at `(1,0)` and discharge by the dedicated refutation.
  have hSpecialized :
      BddBelow
          (Set.range
            (fun x : Fin 2 → ℝ => (1 : ℝ) * firstProfile x + (0 : ℝ) * secondProfile x)) ∧
        sInf
            (Set.range
              (fun x : Fin 2 → ℝ => (1 : ℝ) * firstProfile x + (0 : ℝ) * secondProfile x)) = 0 := by
    have hOneNonneg : (0 : ℝ) ≤ 1 := by norm_num
    have hZeroNonneg : (0 : ℝ) ≤ 0 := by norm_num
    exact hUniversal 1 0 hOneNonneg hZeroNonneg
  exact not_zero_infimum_one_zero_combination hSpecialized

/-- The universal boundedness-below and zero-infimum clause implies a contradiction. -/
private lemma false_of_zero_infimum_all_multipliers
    (hUniversal : ∀ lambda1 lambda2 : ℝ, 0 ≤ lambda1 → 0 ≤ lambda2 →
      BddBelow
          (Set.range
            (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) ∧
        sInf
            (Set.range
              (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) = 0) :
    False := by
  -- Route correction: this packages the semantic contradiction as a reusable eliminator.
  exact not_zero_infimum_all_multipliers hUniversal

/-- The conjunction of the geometric conditions with the universal multiplier
clause would force the first profile to be bounded below. -/
private lemma bddBelow_firstProfile_of_full_claim
    (hTarget : Convex ℝ firstZeroSublevel ∧
      Convex ℝ secondZeroSublevel ∧
        firstZeroSublevel ∩ secondZeroSublevel = (∅ : Set (Fin 2 → ℝ)) ∧
          (∀ lambda1 lambda2 : ℝ, 0 ≤ lambda1 → 0 ≤ lambda2 →
            BddBelow
                (Set.range
                  (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) ∧
              sInf
                  (Set.range
                    (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) = 0) ∧
            ((![1, 1] : Fin 2 → ℝ) ∈
              Set.rayRecessionCone ℝ firstZeroSublevel ∩ Set.rayRecessionCone ℝ secondZeroSublevel)) :
    BddBelow (Set.range (fun x : Fin 2 → ℝ => firstProfile x)) := by
  -- Route correction: isolate the universal clause from the full conjunction, then specialize.
  have hUniversal :
      ∀ lambda1 lambda2 : ℝ, 0 ≤ lambda1 → 0 ≤ lambda2 →
        BddBelow
            (Set.range
              (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) ∧
          sInf
              (Set.range
                (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) = 0 :=
    hTarget.2.2.2.1
  -- The dedicated specialization helper yields the bounded-below conclusion for `range f₁`.
  exact bddBelow_firstProfile_of_all_multipliers hUniversal

/-- Convexity, disjointness, and common diagonal recession of the zero sublevels
cannot hold together with boundedness below and infimum zero for all nonnegative multipliers. -/
private lemma not_full_multiplier_claim :
    ¬ (Convex ℝ firstZeroSublevel ∧
      Convex ℝ secondZeroSublevel ∧
        firstZeroSublevel ∩ secondZeroSublevel = (∅ : Set (Fin 2 → ℝ)) ∧
          (∀ lambda1 lambda2 : ℝ, 0 ≤ lambda1 → 0 ≤ lambda2 →
            BddBelow
                (Set.range
                  (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) ∧
              sInf
                  (Set.range
                    (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) = 0) ∧
            ((![1, 1] : Fin 2 → ℝ) ∈
              Set.rayRecessionCone ℝ firstZeroSublevel ∩ Set.rayRecessionCone ℝ secondZeroSublevel)) := by
  intro hTarget
  -- Route correction: convert the conjunction into the concrete bounded-below claim for `range f₁`.
  have hBddBelowRangeF1 :
      BddBelow (Set.range (fun x : Fin 2 → ℝ => firstProfile x)) :=
    bddBelow_firstProfile_of_full_claim hTarget
  -- This contradicts the explicit unbounded-below witness along the vertical ray.
  exact not_bddBelow_firstProfile_range hBddBelowRangeF1

/-- The geometric conditions conjoined with the universal multiplier clause imply a contradiction. -/
private lemma false_of_full_multiplier_claim :
    (Convex ℝ firstZeroSublevel ∧
      Convex ℝ secondZeroSublevel ∧
        firstZeroSublevel ∩ secondZeroSublevel = (∅ : Set (Fin 2 → ℝ)) ∧
          (∀ lambda1 lambda2 : ℝ, 0 ≤ lambda1 → 0 ≤ lambda2 →
            BddBelow
                (Set.range
                  (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) ∧
              sInf
                  (Set.range
                    (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) = 0) ∧
            ((![1, 1] : Fin 2 → ℝ) ∈
              Set.rayRecessionCone ℝ firstZeroSublevel ∩ Set.rayRecessionCone ℝ secondZeroSublevel)) → False := by
  intro hTarget
  -- Route correction: expose the contradiction as an elimination helper for the main theorem.
  exact not_full_multiplier_claim hTarget

/-- The conjunction of the geometric conditions and the universal multiplier clause is equivalent to false. -/
private lemma full_multiplier_claim_iff_false :
    (Convex ℝ firstZeroSublevel ∧
      Convex ℝ secondZeroSublevel ∧
        firstZeroSublevel ∩ secondZeroSublevel = (∅ : Set (Fin 2 → ℝ)) ∧
          (∀ lambda1 lambda2 : ℝ, 0 ≤ lambda1 → 0 ≤ lambda2 →
            BddBelow
                (Set.range
                  (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) ∧
              sInf
                  (Set.range
                    (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) = 0) ∧
            ((![1, 1] : Fin 2 → ℝ) ∈
              Set.rayRecessionCone ℝ firstZeroSublevel ∩ Set.rayRecessionCone ℝ secondZeroSublevel)) ↔ False := by
  constructor
  · intro hTarget
    -- Route correction: map the target conjunction directly to the established contradiction.
    exact false_of_full_multiplier_claim hTarget
  · intro hFalse
    -- The reverse implication is pure logic: `False` eliminates to any proposition.
    exact False.elim hFalse

/-- The conjunction asserting convexity and disjointness of the two zero sublevels,
a common diagonal ray recession direction, and boundedness below with infimum zero for
every nonnegative linear combination is false. The pair `(1, 0)` yields the first profile,
which is unbounded below along the vertical ray. -/
theorem not_nonneg_multiplier_zero_infimum :
    ¬ (Convex ℝ firstZeroSublevel ∧
      Convex ℝ secondZeroSublevel ∧
        firstZeroSublevel ∩ secondZeroSublevel = (∅ : Set (Fin 2 → ℝ)) ∧
          (∀ lambda1 lambda2 : ℝ, 0 ≤ lambda1 → 0 ≤ lambda2 →
            BddBelow
                (Set.range
                  (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) ∧
              sInf
                  (Set.range
                    (fun x : Fin 2 → ℝ => lambda1 * firstProfile x + lambda2 * secondProfile x)) = 0) ∧
            ((![1, 1] : Fin 2 → ℝ) ∈
              Set.rayRecessionCone ℝ firstZeroSublevel ∩ Set.rayRecessionCone ℝ secondZeroSublevel)) := by
  exact not_full_multiplier_claim

/-- The `ε`-sublevel set of the first planar profile when `k = 0` and of the second
when `k = 1`. -/
def sublevel (k : Fin 2) (ε : ℝ) : Set (Fin 2 → ℝ) :=
  {x | if k = 0 then firstProfile x ≤ ε else secondProfile x ≤ ε}

/-- An index for the planar sublevel family, consisting of a profile and a positive threshold. -/
abbrev PositiveIndex : Type := Fin 2 × {ε : ℝ // 0 < ε}

/-- The sublevel set of the profile and positive threshold specified by `i`. -/
def member (i : PositiveIndex) : Set (Fin 2 → ℝ) :=
  sublevel i.1 i.2.1

/-- The product `√(u² + 1) √(v² + 1)` dominates `uv + 1`. -/
private lemma sqrt_product_ge_mul_add_one (u v : ℝ) :
    u * v + 1 ≤ Real.sqrt (u ^ 2 + 1) * Real.sqrt (v ^ 2 + 1) := by
  -- Compare the squares and identify the gap with `(u - v)^2`.
  have hu : (Real.sqrt (u ^ 2 + 1)) ^ 2 = u ^ 2 + 1 := by
    rw [Real.sq_sqrt]
    positivity
  have hv : (Real.sqrt (v ^ 2 + 1)) ^ 2 = v ^ 2 + 1 := by
    rw [Real.sq_sqrt]
    positivity
  have hu' : (Real.sqrt (1 + u ^ 2)) ^ 2 = u ^ 2 + 1 := by
    simpa [add_comm] using hu
  have hv' : (Real.sqrt (1 + v ^ 2)) ^ 2 = v ^ 2 + 1 := by
    simpa [add_comm] using hv
  have hdiff :
      (Real.sqrt (u ^ 2 + 1) * Real.sqrt (v ^ 2 + 1)) ^ 2 - (u * v + 1) ^ 2 = (u - v) ^ 2 := by
    ring_nf
    rw [hu', hv']
    ring
  have hsq : (u * v + 1) ^ 2 ≤ (Real.sqrt (u ^ 2 + 1) * Real.sqrt (v ^ 2 + 1)) ^ 2 := by
    have hnonneg : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
    linarith
  have hright_nonneg : 0 ≤ Real.sqrt (u ^ 2 + 1) * Real.sqrt (v ^ 2 + 1) := by
    positivity
  exact le_of_sq_le_sq hsq hright_nonneg

/-- The scalar function `u ↦ √(u² + 1)` satisfies the convex combination inequality. -/
private lemma sqrt_sq_add_one_convex_combination
    (u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Real.sqrt ((a * u + b * v) ^ 2 + 1) ≤
      a * Real.sqrt (u ^ 2 + 1) + b * Real.sqrt (v ^ 2 + 1) := by
  -- First control the mixed product by the previous helper.
  have hu : (Real.sqrt (u ^ 2 + 1)) ^ 2 = u ^ 2 + 1 := by
    rw [Real.sq_sqrt]
    positivity
  have hv : (Real.sqrt (v ^ 2 + 1)) ^ 2 = v ^ 2 + 1 := by
    rw [Real.sq_sqrt]
    positivity
  have hu' : (Real.sqrt (1 + u ^ 2)) ^ 2 = u ^ 2 + 1 := by
    simpa [add_comm] using hu
  have hv' : (Real.sqrt (1 + v ^ 2)) ^ 2 = v ^ 2 + 1 := by
    simpa [add_comm] using hv
  have hprod : u * v + 1 ≤ Real.sqrt (u ^ 2 + 1) * Real.sqrt (v ^ 2 + 1) :=
    sqrt_product_ge_mul_add_one u v
  -- Then compare the two squares and extract the desired inequality.
  have hleftsq : (Real.sqrt ((a * u + b * v) ^ 2 + 1)) ^ 2 = (a * u + b * v) ^ 2 + 1 := by
    rw [Real.sq_sqrt]
    positivity
  have hdiff :
      (a * Real.sqrt (u ^ 2 + 1) + b * Real.sqrt (v ^ 2 + 1)) ^ 2 -
        ((a * u + b * v) ^ 2 + 1) =
        2 * a * b * (Real.sqrt (u ^ 2 + 1) * Real.sqrt (v ^ 2 + 1) - (u * v + 1)) := by
    ring_nf
    rw [hu', hv']
    nlinarith [hab]
  have hterm_nonneg :
      0 ≤ 2 * a * b * (Real.sqrt (u ^ 2 + 1) * Real.sqrt (v ^ 2 + 1) - (u * v + 1)) := by
    apply mul_nonneg
    · nlinarith
    · linarith
  have hsq :
      (Real.sqrt ((a * u + b * v) ^ 2 + 1)) ^ 2 ≤
        (a * Real.sqrt (u ^ 2 + 1) + b * Real.sqrt (v ^ 2 + 1)) ^ 2 := by
    have hdiff_nonneg :
        0 ≤ (a * Real.sqrt (u ^ 2 + 1) + b * Real.sqrt (v ^ 2 + 1)) ^ 2 -
          ((a * u + b * v) ^ 2 + 1) := by
      rw [hdiff]
      exact hterm_nonneg
    linarith
  have hright_nonneg : 0 ≤ a * Real.sqrt (u ^ 2 + 1) + b * Real.sqrt (v ^ 2 + 1) := by
    positivity
  exact le_of_sq_le_sq hsq hright_nonneg

/-- Both profiles take the value `√(t² + 1) - t` at `![t, t]`, and for
positive `t` the value is at most `1 / t`. -/
private lemma diagonal_gap_le_inv (t : ℝ) (ht : 0 < t) :
    firstProfile (![t, t] : Fin 2 → ℝ) = Real.sqrt (t ^ 2 + 1) - t ∧
      secondProfile (![t, t] : Fin 2 → ℝ) = Real.sqrt (t ^ 2 + 1) - t ∧
      Real.sqrt (t ^ 2 + 1) - t ≤ 1 / t := by
  constructor
  · -- On the diagonal, `f₁` is exactly the scalar gap.
    simp [firstProfile]
  constructor
  · -- The same diagonal identity holds for `f₂`.
    simp [secondProfile]
  · -- Bound the gap by comparing `√(t² + 1)` with `t + 1 / t`.
    have hsqrt_le : Real.sqrt (t ^ 2 + 1) ≤ t + 1 / t := by
      refine Real.sqrt_le_iff.mpr ?_
      constructor
      · positivity
      · have htne : t ≠ 0 := ne_of_gt ht
        field_simp [htne]
        nlinarith
    linarith

/-- Either planar profile has a closed sublevel at every real threshold. -/
private lemma isClosed_sublevel (k : Fin 2) (ε : ℝ) :
    IsClosed (sublevel k ε) := by
  fin_cases k
  · -- The `k = 0` branch is a closed sublevel set of a continuous function.
    have hcoord0 : Continuous fun x : Fin 2 → ℝ => x 0 := continuous_apply 0
    have hcoord1 : Continuous fun x : Fin 2 → ℝ => x 1 := continuous_apply 1
    have hsqrt : Continuous fun x : Fin 2 → ℝ => Real.sqrt ((x 0) ^ 2 + 1) := by
      exact Real.continuous_sqrt.comp ((hcoord0.pow 2).add continuous_const)
    have hfun : Continuous fun x : Fin 2 → ℝ => firstProfile x := by
      exact hsqrt.sub hcoord1
    simpa [sublevel] using (isClosed_le hfun continuous_const)
  · -- The `k = 1` branch is symmetric.
    have hcoord0 : Continuous fun x : Fin 2 → ℝ => x 0 := continuous_apply 0
    have hcoord1 : Continuous fun x : Fin 2 → ℝ => x 1 := continuous_apply 1
    have hsqrt : Continuous fun x : Fin 2 → ℝ => Real.sqrt ((x 1) ^ 2 + 1) := by
      exact Real.continuous_sqrt.comp ((hcoord1.pow 2).add continuous_const)
    have hfun : Continuous fun x : Fin 2 → ℝ => secondProfile x := by
      exact hsqrt.sub hcoord0
    simpa [sublevel] using (isClosed_le hfun continuous_const)

/-- Either planar profile has a convex sublevel at every real threshold. -/
private lemma convex_sublevel (k : Fin 2) (ε : ℝ) :
    Convex ℝ (sublevel k ε) := by
  fin_cases k
  · -- For `k = 0`, propagate the scalar convexity estimate along convex combinations.
    intro x hx y hy a b ha hb hab
    simp [sublevel, firstProfile] at hx hy ⊢
    have hx' : Real.sqrt ((x 0) ^ 2 + 1) ≤ x 1 + ε := by
      linarith
    have hy' : Real.sqrt ((y 0) ^ 2 + 1) ≤ y 1 + ε := by
      linarith
    have hcoord0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
      simp [Pi.smul_apply]
    have hcoord1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by
      simp [Pi.smul_apply]
    have hax : a * Real.sqrt ((x 0) ^ 2 + 1) ≤ a * (x 1 + ε) :=
      mul_le_mul_of_nonneg_left hx' ha
    have hby : b * Real.sqrt ((y 0) ^ 2 + 1) ≤ b * (y 1 + ε) :=
      mul_le_mul_of_nonneg_left hy' hb
    have hadd :
        a * Real.sqrt ((x 0) ^ 2 + 1) + b * Real.sqrt ((y 0) ^ 2 + 1) ≤
          a * (x 1 + ε) + b * (y 1 + ε) :=
      add_le_add hax hby
    have htarget : Real.sqrt ((a * x 0 + b * y 0) ^ 2 + 1) ≤ a * x 1 + b * y 1 + ε := by
      calc
        Real.sqrt ((a * x 0 + b * y 0) ^ 2 + 1)
            ≤ a * Real.sqrt ((x 0) ^ 2 + 1) + b * Real.sqrt ((y 0) ^ 2 + 1) :=
          sqrt_sq_add_one_convex_combination (x 0) (y 0) a b ha hb hab
        _ ≤ a * (x 1 + ε) + b * (y 1 + ε) := hadd
        _ = a * x 1 + b * y 1 + ε := by
          calc
            a * (x 1 + ε) + b * (y 1 + ε) = a * x 1 + b * y 1 + (a + b) * ε := by ring
            _ = a * x 1 + b * y 1 + ε := by rw [hab]; ring
    simpa [add_comm, add_left_comm, add_assoc] using htarget
  · -- The `k = 1` branch is the same argument with the coordinates exchanged.
    intro x hx y hy a b ha hb hab
    simp [sublevel, secondProfile] at hx hy ⊢
    have hx' : Real.sqrt ((x 1) ^ 2 + 1) ≤ x 0 + ε := by
      linarith
    have hy' : Real.sqrt ((y 1) ^ 2 + 1) ≤ y 0 + ε := by
      linarith
    have hcoord0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by
      simp [Pi.smul_apply]
    have hcoord1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by
      simp [Pi.smul_apply]
    have hax : a * Real.sqrt ((x 1) ^ 2 + 1) ≤ a * (x 0 + ε) :=
      mul_le_mul_of_nonneg_left hx' ha
    have hby : b * Real.sqrt ((y 1) ^ 2 + 1) ≤ b * (y 0 + ε) :=
      mul_le_mul_of_nonneg_left hy' hb
    have hadd :
        a * Real.sqrt ((x 1) ^ 2 + 1) + b * Real.sqrt ((y 1) ^ 2 + 1) ≤
          a * (x 0 + ε) + b * (y 0 + ε) :=
      add_le_add hax hby
    have htarget : Real.sqrt ((a * x 1 + b * y 1) ^ 2 + 1) ≤ a * x 0 + b * y 0 + ε := by
      calc
        Real.sqrt ((a * x 1 + b * y 1) ^ 2 + 1)
            ≤ a * Real.sqrt ((x 1) ^ 2 + 1) + b * Real.sqrt ((y 1) ^ 2 + 1) :=
          sqrt_sq_add_one_convex_combination (x 1) (y 1) a b ha hb hab
        _ ≤ a * (x 0 + ε) + b * (y 0 + ε) := hadd
        _ = a * x 0 + b * y 0 + ε := by
          calc
            a * (x 0 + ε) + b * (y 0 + ε) = a * x 0 + b * y 0 + (a + b) * ε := by ring
            _ = a * x 0 + b * y 0 + ε := by rw [hab]; ring
    simpa [add_comm, add_left_comm, add_assoc] using htarget

/-- Every finite subfamily of the positive planar sublevels has a common diagonal point. -/
lemma finset_iInter_nonempty (s : Finset PositiveIndex) :
    (⋂ i ∈ s, member i).Nonempty := by
  let T : ℝ := s.sum (fun j => 1 / j.2.1) + 1
  -- The witness is the diagonal point `![T, T]`.
  have hsum_nonneg : 0 ≤ s.sum (fun j => 1 / j.2.1) := by
    refine Finset.sum_nonneg ?_
    intro j hj
    exact le_of_lt (one_div_pos.mpr j.2.2)
  have hTpos : 0 < T := by
    dsimp [T]
    linarith
  refine ⟨![T, T], ?_⟩
  refine Set.mem_iInter₂.mpr ?_
  intro i hi
  rcases i with ⟨k, εsub⟩
  rcases εsub with ⟨ε, hε⟩
  have hsumLower : 1 / ε ≤ s.sum (fun j => 1 / j.2.1) := by
    exact Finset.single_le_sum (fun j hj => le_of_lt (one_div_pos.mpr j.2.2)) hi
  have hTge : 1 / ε ≤ T := by
    dsimp [T]
    linarith
  have hInvLe : 1 / T ≤ ε := by
    have hmul : 1 ≤ ε * T := by
      have hmul' := mul_le_mul_of_nonneg_left hTge (le_of_lt hε)
      have hεne : ε ≠ 0 := ne_of_gt hε
      simpa [hεne, mul_comm, mul_left_comm, mul_assoc] using hmul'
    simpa [one_div] using (inv_le_iff_one_le_mul₀ hTpos).2 hmul
  have hdiag := diagonal_gap_le_inv T hTpos
  rcases hdiag with ⟨hf1, hf2, hbound⟩
  fin_cases k
  · -- In the `f₁` branch, the diagonal estimate is below every threshold in the finite set.
    simpa [member, sublevel, hf1] using le_trans hbound hInvLe
  · -- The `f₂` branch is identical on the diagonal.
    simpa [member, sublevel, hf2] using le_trans hbound hInvLe

/-- Every real number `a` is strictly below `√(a² + 1)`. -/
private lemma lt_sqrt_sq_add_one (a : ℝ) : a < Real.sqrt (a ^ 2 + 1) := by
  by_cases ha : a < 0
  · -- Negative numbers are automatically below the nonnegative square root.
    exact lt_of_lt_of_le ha (Real.sqrt_nonneg _)
  · -- For `a ≥ 0`, compare squares.
    have ha0 : 0 ≤ a := le_of_not_gt ha
    have hsq : (Real.sqrt (a ^ 2 + 1)) ^ 2 = a ^ 2 + 1 := by
      rw [Real.sq_sqrt]
      positivity
    have hsqrt_nonneg : 0 ≤ Real.sqrt (a ^ 2 + 1) := Real.sqrt_nonneg _
    nlinarith

/-- The positive sublevels of the two convex square-root profiles form a family of
nonempty closed convex planar sets. Every subfamily of at most three members intersects,
while the full intersection is empty. This gives a Helly counterexample for an infinite
family without a no-common-recession condition. -/
theorem helly_counterexample :
    (∀ i : PositiveIndex,
      (member i).Nonempty ∧
        IsClosed (member i) ∧
          Convex ℝ (member i)) ∧
      (∀ s : Finset PositiveIndex,
        s.card ≤ 3 → (⋂ i ∈ s, member i).Nonempty) ∧
      (⋂ i : PositiveIndex, member i) = (∅ : Set (Fin 2 → ℝ)) :=
by
  constructor
  · intro i
    -- Reuse the finite-intersection helper on the singleton family for nonemptiness.
    refine ⟨?_, ?_⟩
    · have hsingle := finset_iInter_nonempty ({i} : Finset PositiveIndex)
      simpa [member] using hsingle
    · exact ⟨
        by
          -- Closedness comes from continuity of the defining function.
          simpa [member] using
            isClosed_sublevel i.1 i.2.1,
        by
          -- Convexity is inherited from the convex square-root profile.
          simpa [member] using
            convex_sublevel i.1 i.2.1
      ⟩
  constructor
  · intro s hs
    -- We prove the stronger statement that every finite subcollection intersects.
    exact finset_iInter_nonempty s
  · -- The full intersection is empty because it would force the impossible chain
    -- `x 0 < x 1 < x 0`.
    apply Set.eq_empty_iff_forall_notMem.2
    intro x hx
    have hF1_nonpos : firstProfile x ≤ 0 := by
      -- Otherwise choose a smaller positive threshold and violate membership.
      by_contra hpos
      have hε : 0 < firstProfile x / 2 := by
        linarith
      have hxε : x ∈ member ((0 : Fin 2), ⟨firstProfile x / 2, hε⟩) := by
        exact Set.mem_iInter.mp hx ((0 : Fin 2), ⟨firstProfile x / 2, hε⟩)
      have hxineq : firstProfile x ≤ firstProfile x / 2 := by
        simpa [member, sublevel] using hxε
      linarith
    have hF2_nonpos : secondProfile x ≤ 0 := by
      -- The symmetric argument treats the second family.
      by_contra hpos
      have hε : 0 < secondProfile x / 2 := by
        linarith
      have hxε : x ∈ member ((1 : Fin 2), ⟨secondProfile x / 2, hε⟩) := by
        exact Set.mem_iInter.mp hx ((1 : Fin 2), ⟨secondProfile x / 2, hε⟩)
      have hxineq : secondProfile x ≤ secondProfile x / 2 := by
        simpa [member, sublevel] using hxε
      linarith
    have h01 : Real.sqrt ((x 0) ^ 2 + 1) ≤ x 1 := by
      simpa [firstProfile] using hF1_nonpos
    have h10 : Real.sqrt ((x 1) ^ 2 + 1) ≤ x 0 := by
      simpa [secondProfile] using hF2_nonpos
    have hx0_lt_x1 : x 0 < x 1 := by
      exact lt_of_lt_of_le (lt_sqrt_sq_add_one (x 0)) h01
    have hx1_lt_x0 : x 1 < x 0 := by
      exact lt_of_lt_of_le (lt_sqrt_sq_add_one (x 1)) h10
    exact (lt_irrefl (x 0)) (lt_trans hx0_lt_x1 hx1_lt_x0)

end ReasLib.Analysis.Convex.HyperbolicSublevels
