/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Support functions of Euclidean balls

The real support function of the closed unit ball is the Euclidean norm of
the direction, and the supremum is attained. For a ball centered at `a` with
radius `r ≥ 0`, the support is the dot product with `a` plus `r` times the norm
of the direction. A nonnegative sublevel `β` of half the squared norm is the
closed ball of radius `√(2 * β)`.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 13.
-/

public section

open scoped Pointwise

namespace SupportFunction

/-- The Euclidean norm of a direction is the supremum of its dot products over the unit
Euclidean ball, which is also the real support function of that ball. -/
theorem sqrt_eq_sSup_dotProduct_eq_supportFunction_unitBall {n : ℕ} (x : Fin n → ℝ) :
    let B : Set (Fin n → ℝ) := {y | Real.sqrt (dotProduct y y) ≤ 1}
    Real.sqrt (dotProduct x x) = sSup ((fun y => dotProduct x y) '' B) ∧
      sSup ((fun y => dotProduct x y) '' B) = supportFunction B x := by
  intro B
  obtain ⟨y, hyB, hyEq⟩ := EuclideanSpace.exists_dotProduct_eq_sqrt_on_unitBall x
  let S := (fun y => dotProduct x y) '' B
  have hmem : Real.sqrt (dotProduct x x) ∈ S := ⟨y, hyB, hyEq⟩
  have hUpper : ∀ r ∈ S, r ≤ Real.sqrt (dotProduct x x) := by
    rintro _ ⟨z, hz, rfl⟩
    exact EuclideanSpace.dotProduct_le_sqrt_of_mem_unitBall x z hz
  refine ⟨le_antisymm (le_csSup ⟨_, hUpper⟩ hmem) (csSup_le ⟨_, hmem⟩ hUpper), ?_⟩
  exact (supportFunction_eq_sSup_image_dotProduct B x).symm

/-- The dot product in direction `x` over the unit Euclidean ball scaled by a nonnegative
`lam` and translated by `a` is bounded above by `dotProduct x a + lam * √(dotProduct x x)`. -/
theorem dotProduct_le_of_mem_translated_smul_unitBall {n : ℕ}
    (a x z : Fin n → ℝ) (lam : ℝ) (hlam : 0 ≤ lam) :
    let B : Set (Fin n → ℝ) := {y | Real.sqrt (dotProduct y y) ≤ 1}
    z ∈ ({a} : Set (Fin n → ℝ)) + (lam • B) →
      dotProduct x z ≤ dotProduct x a + lam * Real.sqrt (dotProduct x x) := by
  intro B hz
  rcases Set.mem_add.mp hz with ⟨u, hu, v, hv, rfl⟩
  have hua : u = a := Set.mem_singleton_iff.mp hu
  subst u
  rcases Set.mem_smul_set.mp hv with ⟨y, hy, rfl⟩
  have hdot := EuclideanSpace.dotProduct_le_sqrt_of_mem_unitBall x y hy
  calc
    dotProduct x (a + lam • y) = dotProduct x a + lam * dotProduct x y := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    _ ≤ dotProduct x a + lam * Real.sqrt (dotProduct x x) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hdot hlam)

/-- Translating and scaling a maximizing vector for the unit Euclidean ball gives a point
in `{a} + lam • B` with dot product `dotProduct x a + lam * √(dotProduct x x)`, for any
real scale `lam`. -/
theorem exists_dotProduct_eq_on_translated_smul_unitBall {n : ℕ}
    (a x : Fin n → ℝ) (lam : ℝ) :
    let B : Set (Fin n → ℝ) := {y | Real.sqrt (dotProduct y y) ≤ 1}
    ∃ z ∈ ({a} : Set (Fin n → ℝ)) + (lam • B),
      dotProduct x z = dotProduct x a + lam * Real.sqrt (dotProduct x x) := by
  intro B
  obtain ⟨y, hyB, hyEq⟩ := EuclideanSpace.exists_dotProduct_eq_sqrt_on_unitBall x
  refine ⟨a + lam • y, Set.add_mem_add (by simp) (Set.mem_smul_set.mpr ⟨y, hyB, rfl⟩), ?_⟩
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hyEq]

/-- The real support function of the unit Euclidean ball scaled by a nonnegative `lam`
and translated by `a` is `dotProduct x a + lam * √(dotProduct x x)` in direction `x`. -/
theorem supportFunction_translated_smul_unitBall {n : ℕ} (a x : Fin n → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam) :
    let B : Set (Fin n → ℝ) := {y | Real.sqrt (dotProduct y y) ≤ 1}
    supportFunction (({a} : Set (Fin n → ℝ)) + (lam • B)) x =
      dotProduct x a + lam * Real.sqrt (dotProduct x x) := by
  intro B
  let C := ({a} : Set (Fin n → ℝ)) + (lam • B)
  let S := (fun z => dotProduct x z) '' C
  obtain ⟨z, hzC, hzEq⟩ := exists_dotProduct_eq_on_translated_smul_unitBall a x lam
  have hmem : dotProduct x a + lam * Real.sqrt (dotProduct x x) ∈ S := ⟨z, hzC, hzEq⟩
  have hUpper : ∀ r ∈ S, r ≤ dotProduct x a + lam * Real.sqrt (dotProduct x x) := by
    rintro _ ⟨w, hw, rfl⟩
    exact dotProduct_le_of_mem_translated_smul_unitBall a x w lam hlam hw
  change supportFunction C x = _
  rw [supportFunction_eq_sSup_image_dotProduct]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hUpper) (le_csSup ⟨_, hUpper⟩ hmem)

/-- For nonnegative `β`, the set `{z | (1/2) * ⟪z, z⟫ ≤ β}` is the unit
Euclidean ball scaled by `√(2 * β)`, including the zero-radius case. -/
theorem half_dotProduct_sublevel_eq_smul_unitBall {n : Nat} (β : ℝ)
    (hβ : 0 ≤ β) :
    {z : Fin n → ℝ | (1 / 2 : ℝ) * dotProduct z z ≤ β} =
      (Real.sqrt (2 * β)) • {y : Fin n → ℝ | Real.sqrt (dotProduct y y) ≤ (1 : ℝ)} := by
  classical
  set lam : ℝ := Real.sqrt (2 * β)
  have h2β : 0 ≤ 2 * β := by nlinarith [hβ]
  have hlam_nonneg : 0 ≤ lam := by simp [lam]
  ext z
  constructor
  · intro hz
    have hz' : (1 / 2 : ℝ) * dotProduct z z ≤ β := by simpa using hz
    have hz2β : dotProduct z z ≤ 2 * β := by nlinarith [hz']
    by_cases hlam0 : lam = 0
    · have h2β0 : 2 * β = 0 := by
        have : Real.sqrt (2 * β) = 0 := by simpa [lam] using hlam0
        exact (Real.sqrt_eq_zero h2β).1 this
      have hz0 : z = 0 := by
        have hnn : 0 ≤ dotProduct z z :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
        have hle0 : dotProduct z z ≤ 0 := by simpa [h2β0] using hz2β
        have hz00 : dotProduct z z = 0 := le_antisymm hle0 hnn
        exact dotProduct_self_eq_zero.1 hz00
      refine (Set.mem_smul_set).2 ⟨0, by simp, ?_⟩
      simp [hz0, hlam0]
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam0)
      let y : Fin n → ℝ := (1 / lam) • z
      have hy_le : dotProduct y y ≤ (1 : ℝ) := by
        have hy :
            dotProduct y y = (1 / lam) ^ 2 * dotProduct z z := by
          simp [y, smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two, mul_left_comm,
            mul_comm]
        have hmul : (1 / lam) ^ 2 * dotProduct z z ≤ (1 / lam) ^ 2 * (2 * β) :=
          mul_le_mul_of_nonneg_left hz2β (sq_nonneg _)
        have hscale : (1 / lam) ^ 2 * (2 * β) = 1 := by
          have hlam_sq : lam ^ 2 = 2 * β := by simpa [lam] using (Real.sq_sqrt h2β)
          calc
            (1 / lam) ^ 2 * (2 * β) = (1 / lam) ^ 2 * (lam ^ 2) := by simp [hlam_sq]
            _ = ((1 / lam) * lam) ^ 2 := (mul_pow _ _ _).symm
            _ = 1 := by rw [one_div, inv_mul_cancel₀ hlam0, one_pow]
        have : dotProduct y y ≤ 1 := by
          have := le_trans hmul (le_of_eq hscale)
          simpa [hy] using this
        simpa using this
      have hyB : y ∈ {y : Fin n → ℝ | Real.sqrt (dotProduct y y) ≤ (1 : ℝ)} := by
        have : Real.sqrt (dotProduct y y) ≤ (1 : ℝ) := by
          refine (Real.sqrt_le_left (x := dotProduct y y) (y := (1 : ℝ)) (by norm_num)).2 ?_
          simpa using hy_le
        simpa using this
      refine (Set.mem_smul_set).2 ⟨y, hyB, ?_⟩
      have hne : lam ≠ 0 := hlam_pos.ne'
      simp [y, smul_smul, one_div, hne]
  · rintro hz
    rcases (Set.mem_smul_set).1 hz with ⟨y, hyB, rfl⟩
    have hy_le : dotProduct y y ≤ (1 : ℝ) := by
      have hy_sqrt : Real.sqrt (dotProduct y y) ≤ (1 : ℝ) := by simpa using hyB
      have :=
        (Real.sqrt_le_left (x := dotProduct y y) (y := (1 : ℝ)) (by norm_num)).1 hy_sqrt
      simpa [pow_two] using this
    have hsq : lam ^ 2 = 2 * β := by simpa [lam] using (Real.sq_sqrt h2β)
    have hz2β : dotProduct (lam • y) (lam • y) ≤ 2 * β := by
      have hdot :
          dotProduct (lam • y) (lam • y) = lam ^ 2 * dotProduct y y := by
        simp [smul_dotProduct, dotProduct_smul, smul_eq_mul, pow_two, mul_left_comm,
          mul_comm]
      rw [hdot, ← hsq]
      exact mul_le_of_le_one_right (sq_nonneg lam) hy_le
    have : (1 / 2 : ℝ) * dotProduct (lam • y) (lam • y) ≤ β := by nlinarith [hz2β]
    simpa [lam] using this

end SupportFunction
