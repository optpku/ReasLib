/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Tactic.Ring
import ReasLib.GroupTheory.FreeGroup.ElementaryNielsen

/-!
# Exponent sums in free groups

The exponent sum at a generator is the integer-valued homomorphism
that takes that generator to one and every other generator to zero.
For any two distinct generators, an automorphism can make the
exponent sum of a given word vanish at one of them. Elementary
Nielsen transvections act by integer shears on the two exponent
sums, so the proof reduces them by Euclidean division.
-/

public section

namespace FreeGroup

private noncomputable def letterExponent {X : Type*} (x y : X) : ℤ := by
  classical
  exact if y = x then 1 else 0

/-- The exponent-sum homomorphism at `x`, sending `x` to `1` and every other generator to
`0` in the additive notation of `ℤ`. -/
noncomputable def exponentSumHom {X : Type*} (x : X) : FreeGroup X →* Multiplicative ℤ :=
  FreeGroup.lift fun y ↦ Multiplicative.ofAdd (letterExponent x y)

@[simp] private theorem exponentSumHom_of {X : Type*} (x y : X) :
    exponentSumHom x (FreeGroup.of y) = Multiplicative.ofAdd (letterExponent x y) :=
  FreeGroup.lift_apply_of

/-- The exponent sum of the generator `x` in the free-group word `r`. -/
@[expose] noncomputable def exponentSum {X : Type*} (x : X) (r : FreeGroup X) : ℤ :=
  (exponentSumHom x r).toAdd

private theorem shear {X : Type*} {x y : X} (hxy : x ≠ y) (k : ℤ) (r : FreeGroup X) :
    let e := (FreeGroupBasis.ofFreeGroup X).elementaryNielsenTransvection x y hxy ^ k
    (exponentSumHom x (e r)).toAdd = (exponentSumHom x r).toAdd ∧
    (exponentSumHom y (e r)).toAdd = (exponentSumHom y r).toAdd + k * (exponentSumHom x r).toAdd := by
  classical
  let E := (FreeGroupBasis.ofFreeGroup X).elementaryNielsenTransvection x y hxy
  have hself : E (FreeGroup.of x) = FreeGroup.of x * FreeGroup.of y := by
    simpa only [FreeGroupBasis.ofFreeGroup_apply] using
      (FreeGroupBasis.ofFreeGroup X).elementaryNielsenTransvection_apply_fst x y hxy
  have hother (z : X) (hz : z ≠ x) : E (FreeGroup.of z) = FreeGroup.of z := by
    simpa only [FreeGroupBasis.ofFreeGroup_apply] using
      (FreeGroupBasis.ofFreeGroup X).elementaryNielsenTransvection_apply_of_ne x y hxy hz
  have hfix : ∀ r, (exponentSumHom x (E r)).toAdd = (exponentSumHom x r).toAdd := by
    have eq : (exponentSumHom x).comp E.toMonoidHom = exponentSumHom x := by
      apply FreeGroup.ext_hom
      intro z
      by_cases hz : z = x
      · subst z
        simp [hself, letterExponent, hxy.symm]
      · simp [hother z hz, letterExponent, hz]
    exact fun r ↦ congrArg Multiplicative.toAdd (DFunLike.congr_fun eq r)
  have hstep : ∀ r,
      (exponentSumHom y (E r)).toAdd = (exponentSumHom y r).toAdd + (exponentSumHom x r).toAdd := by
    have eq : (exponentSumHom y).comp E.toMonoidHom = exponentSumHom y * exponentSumHom x := by
      apply FreeGroup.ext_hom
      intro z
      by_cases hz : z = x
      · subst z
        simp [hself, letterExponent, hxy]
      · simp [hother z hz, letterExponent, hz]
    exact fun r ↦ congrArg Multiplicative.toAdd (DFunLike.congr_fun eq r)
  change (exponentSumHom x ((E ^ k) r)).toAdd = _ ∧ (exponentSumHom y ((E ^ k) r)).toAdd = _
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, MulAut.mul_apply, hfix, hstep, ih.1, ih.2]
      exact ⟨rfl, by ring⟩
  | pred k ih =>
      let n : ℤ := -(k : ℤ)
      have hk : E * E ^ (n - 1) = E ^ n := by
        calc
          E * E ^ (n - 1) = E ^ (1 : ℤ) * E ^ (n - 1) := by simp
          _ = E ^ (1 + (n - 1)) := (zpow_add _ _ _).symm
          _ = E ^ n := by congr 1; omega
      have hx := hfix ((E ^ (n - 1)) r)
      have hy := hstep ((E ^ (n - 1)) r)
      rw [← MulAut.mul_apply, hk] at hx hy
      change (exponentSumHom x ((E ^ (n - 1)) r)).toAdd = _ ∧
        (exponentSumHom y ((E ^ (n - 1)) r)).toAdd = _ + (n - 1) * _
      refine ⟨hx.symm.trans ih.1, ?_⟩
      rw [show (exponentSumHom y ((E ^ n) r)).toAdd = _ from ih.2, ← hx, ih.1] at hy
      rw [sub_mul, one_mul]
      dsimp [n] at *
      omega

/-- For two distinct generators `x` and `y`, a free-group automorphism sends `r` to a
word whose exponent sum at `x` or at `y` is zero. -/
theorem exists_automorphism_exponentSum_eq_zero_of_ne {X : Type*}
    {x y : X} (hxy : x ≠ y) (r : FreeGroup X) :
    ∃ e : MulAut (FreeGroup X), exponentSum x (e r) = 0 ∨ exponentSum y (e r) = 0 := by
  suffices aux : ∀ n : ℕ, ∀ (x y : X), x ≠ y → ∀ r : FreeGroup X,
      (exponentSum x r).natAbs = n →
      ∃ e : MulAut (FreeGroup X),
        exponentSum x (e r) = 0 ∨ exponentSum y (e r) = 0 by
    exact aux _ x y hxy r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro x y hxy r hn
      let a := exponentSum x r
      let b := exponentSum y r
      by_cases ha : a = 0
      · exact ⟨1, Or.inl ha⟩
      let e := (FreeGroupBasis.ofFreeGroup X).elementaryNielsenTransvection x y hxy ^ (-(b / a))
      have he : exponentSum y (e r) = b % a := by
        have hs := (shear hxy (-(b / a)) r).2
        change exponentSum y (e r) = b + (-(b / a)) * a at hs
        rw [hs, neg_mul, mul_comm (b / a)]
        have := Int.mul_ediv_add_emod b a
        omega
      have hlt : (exponentSum y (e r)).natAbs < n := by
        rw [he, ← hn]
        have h0 := Int.emod_nonneg b ha
        have h1 := Int.emod_lt b ha
        change (b % a).natAbs < a.natAbs
        have h2 : ((b % a).natAbs : ℤ) < (a.natAbs : ℤ) := by rwa [Int.natAbs_of_nonneg h0]
        exact_mod_cast h2
      obtain ⟨f, hf⟩ := ih _ hlt y x hxy.symm (e r) rfl
      exact ⟨f * e, hf.symm⟩

/-- The exponent-sum homomorphism at `x` sends the letter `x` to the multiplicative
form of the integer `1`. -/
@[simp] theorem exponentSumHom_of_self {X : Type*} (x : X) :
    exponentSumHom x (FreeGroup.of x) = Multiplicative.ofAdd 1 := by
  rw [exponentSumHom_of, letterExponent, ite_eq_left rfl]

/-- The exponent-sum homomorphism at `x` sends a different letter to the identity. -/
@[simp] theorem exponentSumHom_of_ne {X : Type*} (x y : X) (hxy : y ≠ x) :
    exponentSumHom x (FreeGroup.of y) = 1 := by
  rw [exponentSumHom_of, letterExponent, ite_eq_right hxy, ofAdd_zero]

/-- The exponent sum of a generator in its own free-group letter is `1`. -/
@[simp] theorem exponentSum_of_self {X : Type*} (x : X) :
    exponentSum x (FreeGroup.of x) = 1 := by
  rw [exponentSum, exponentSumHom_of_self, toAdd_ofAdd]

/-- The exponent sum of `x` in a different generator letter is `0`. -/
@[simp] theorem exponentSum_of_ne {X : Type*} (x y : X) (hxy : y ≠ x) :
    exponentSum x (FreeGroup.of y) = 0 := by
  rw [exponentSum, exponentSumHom_of_ne x y hxy, toAdd_one]

/-- In a free group on at least two generators, an automorphism sends any word `r`
to one with exponent sum zero in some generator. -/
theorem exists_automorphism_exponentSum_eq_zero {X : Type*}
    (r : FreeGroup X) (hX : 2 ≤ Cardinal.mk X) :
    ∃ (α : MulAut (FreeGroup X)) (t : X), exponentSum t (α r) = 0 := by
  obtain ⟨x, y, hxy⟩ := Cardinal.two_le_iff.mp hX
  obtain ⟨α, hx | hy⟩ := exists_automorphism_exponentSum_eq_zero_of_ne hxy r
  · exact ⟨α, x, hx⟩
  · exact ⟨α, y, hy⟩

end FreeGroup
