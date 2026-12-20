/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Ray
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Primitive integer vectors

A nonzero integer vector is primitive when the greatest common divisor of its
absolute coordinates is one. Dividing by the positive coordinate gcd gives a
primitive vector on the same ray. Two nonnegative primitive integer vectors
whose real images lie on the same ray are equal.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 5.1, 9.1, and 9.5.
-/

@[expose] public section

variable {n : ℕ}

/-- An integral vector is primitive if it is nonzero and the gcd of the absolute values of its
coordinates is `1`. -/
def is_primitive_integer_vector (v : Fin n → ℤ) : Prop :=
  v ≠ 0 ∧ Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (v i)) = 1

/-- `is_primitive_integer_vector v` holds exactly when `v ≠ 0` and the gcd of the absolute
values of its coordinates is `1`. -/
theorem is_primitive_integer_vector_iff
    (v : Fin n → ℤ) :
    is_primitive_integer_vector v ↔
      v ≠ 0 ∧ Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (v i)) = 1 :=
  Iff.rfl

open scoped BigOperators

namespace PrimitiveIntegerVector

/-- A nonzero integer vector has a nonzero coordinate. -/
private lemma exists_nonzero_coordinate
    (z : Fin n → ℤ)
    (hz : z ≠ 0) :
    ∃ i : Fin n, z i ≠ 0 := by
  by_contra hcoord
  apply hz
  ext i
  by_contra hi
  exact hcoord ⟨i, hi⟩

/-- The gcd of the coordinate absolute values of a nonzero integer
vector is positive. -/
lemma coordinate_gcd_pos
    (z : Fin n → ℤ)
    (hz : z ≠ 0) :
    0 < Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (z i)) := by
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate z hz
  have hg_dvd :
      Finset.univ.gcd (fun j : Fin n ↦ Int.natAbs (z j)) ∣ Int.natAbs (z i) := by
    exact Finset.gcd_dvd (by simp)
  have hnatabs_ne : Int.natAbs (z i) ≠ 0 := by
    simpa using hi
  have hg_ne :
      Finset.univ.gcd (fun j : Fin n ↦ Int.natAbs (z j)) ≠ 0 := by
    intro hg_zero
    rw [hg_zero] at hg_dvd
    exact hnatabs_ne (by simpa using hg_dvd)
  exact Nat.pos_of_ne_zero hg_ne

/-- Coercing a natural-valued family into `ℤ` commutes with
`Finset.gcd`. -/
private lemma finset_gcd_int_cast_eq_nat_gcd
    (s : Finset (Fin n))
    (f : Fin n → ℕ) :
    s.gcd (fun i ↦ (f i : ℤ)) = ((Finset.gcd s f : ℕ) : ℤ) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha hs
    rw [Finset.gcd_insert, Finset.gcd_insert, hs]
    exact congrArg (fun z : ℕ ↦ (z : ℤ)) (Int.gcd_natCast_natCast (f a) (Finset.gcd s f))

/-- The integer gcd of coordinate absolute values is the coercion of
their natural gcd. -/
private lemma coordinate_gcd_int_cast_eq_nat_gcd_natAbs
    (z : Fin n → ℤ) :
    Finset.univ.gcd (fun i : Fin n ↦ ((z i).natAbs : ℤ)) =
      ((Finset.gcd Finset.univ (fun i : Fin n ↦ Int.natAbs (z i)) : ℕ) : ℤ) := by
  simpa using
    finset_gcd_int_cast_eq_nat_gcd (n := n) Finset.univ (fun i : Fin n ↦ Int.natAbs (z i))

/-- Dividing the coordinates of a nonzero integer vector by their absolute-value gcd
results in coordinates whose absolute values have gcd one. -/
lemma gcd_ediv_eq_one
    (z : Fin n → ℤ)
    (hz : z ≠ 0) :
    Finset.univ.gcd
        (fun i : Fin n ↦
          Int.natAbs (z i / Finset.univ.gcd (fun j : Fin n ↦ Int.natAbs (z j)))) = 1 := by
  set gN : ℕ := Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (z i)) with hgN
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate z hz
  have hg_dvd : ∀ j : Fin n, (gN : ℤ) ∣ z j := by
    intro j
    rw [Int.natCast_dvd]
    simpa [hgN] using (Finset.gcd_dvd (b := j) (f := fun k : Fin n ↦ Int.natAbs (z k)) (by simp))
  have hgcd_one :
      Finset.univ.gcd (fun j : Fin n ↦ Int.natAbs (z j) / gN) = 1 := by
    exact Finset.gcd_div_eq_one (i := i) (by simp) (by simpa using hi)
  refine (Finset.gcd_congr rfl ?_).trans hgcd_one
  intro j hj
  rw [Int.natAbs_ediv_of_dvd (hg_dvd j)]
  simp

/-- For a nonnegative integer vector, the integer coordinate gcd is `1`
whenever the gcd of the coordinate absolute values is `1`. -/
private lemma intGcd_eq_one_of_nonnegative_primitive
    {z : Fin n → ℤ}
    (hz_nonneg : ∀ i : Fin n, 0 ≤ z i)
    (hz_primitive : Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (z i)) = 1) :
    Finset.univ.gcd (fun i : Fin n ↦ z i) = 1 := by
  -- Rewrite the integer gcd through the nonnegative-coordinate normal form `z i = |z i|`.
  calc
    Finset.univ.gcd (fun i : Fin n ↦ z i)
      = Finset.univ.gcd (fun i : Fin n ↦ ((z i).natAbs : ℤ)) := by
          refine Finset.gcd_congr rfl ?_
          intro i hi
          rw [← Int.eq_natAbs_of_nonneg (hz_nonneg i)]
    _ = ((Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (z i)) : ℕ) : ℤ) := by
          exact coordinate_gcd_int_cast_eq_nat_gcd_natAbs z
    _ = 1 := by
          norm_num [hz_primitive]

/-- Nonzero nonnegative integer vectors with coordinate absolute-value gcd one are equal
if their real casts lie on the same ray. -/
lemma eq_of_sameRay_of_nonneg
    {z w : Fin n → ℤ}
    (hz_ne : z ≠ 0)
    (hw_ne : w ≠ 0)
    (hz_nonneg : ∀ i : Fin n, 0 ≤ z i)
    (hw_nonneg : ∀ i : Fin n, 0 ≤ w i)
    (hz_primitive : Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (z i)) = 1)
    (hw_primitive : Finset.univ.gcd (fun i : Fin n ↦ Int.natAbs (w i)) = 1)
    (hsame : SameRay ℝ (fun i ↦ (z i : ℝ)) (fun i ↦ (w i : ℝ))) :
    z = w := by
  -- Convert the primitive natAbs hypotheses to integer gcd statements usable by Bézout.
  have hz_gcd_int : Finset.univ.gcd (fun i : Fin n ↦ z i) = 1 :=
    intGcd_eq_one_of_nonnegative_primitive hz_nonneg hz_primitive
  have hw_gcd_int : Finset.univ.gcd (fun i : Fin n ↦ w i) = 1 :=
    intGcd_eq_one_of_nonnegative_primitive hw_nonneg hw_primitive
  have cast_ne_zero {v : Fin n → ℤ} (hv : v ≠ 0) :
      (fun i ↦ (v i : ℝ)) ≠ 0 := by
    intro hcast
    apply hv
    ext i
    have hi : (v i : ℝ) = 0 := by simpa using congrFun hcast i
    exact_mod_cast hi
  have hz_cast_ne : (fun i ↦ (z i : ℝ)) ≠ 0 := cast_ne_zero hz_ne
  have hw_cast_ne : (fun i ↦ (w i : ℝ)) ≠ 0 := cast_ne_zero hw_ne
  obtain ⟨α, hα_pos, hα⟩ := hsame.exists_pos_left hz_cast_ne hw_cast_ne
  have hα_coord : ∀ i : Fin n, α * (z i : ℝ) = (w i : ℝ) := by
    -- Evaluate the same-ray scaling identity coordinatewise.
    intro i
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hα i
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul Finset.univ (fun i : Fin n ↦ z i)
  have hc_real : (1 : ℝ) =
      Finset.sum Finset.univ (fun i : Fin n ↦ (z i : ℝ) * (c i : ℝ)) := by
    -- Cast the Bézout identity from `ℤ` to `ℝ`.
    have hc_int : (1 : ℤ) = Finset.sum Finset.univ (fun i : Fin n ↦ z i * c i) := by
      simpa [hz_gcd_int] using hc
    exact_mod_cast hc_int
  let k : ℤ := Finset.sum Finset.univ (fun i : Fin n ↦ w i * c i)
  have hk_cast : (k : ℝ) = α := by
    -- Re-express `α` through the Bézout relation, showing that the same-ray scalar is integral.
    calc
      (k : ℝ) = Finset.sum Finset.univ (fun i : Fin n ↦ (w i : ℝ) * (c i : ℝ)) := by
        simp [k]
      _ = Finset.sum Finset.univ (fun i : Fin n ↦ (α * (z i : ℝ)) * (c i : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [hα_coord i]
      _ = α * Finset.sum Finset.univ (fun i : Fin n ↦ (z i : ℝ) * (c i : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
      _ = α * 1 := by
        rw [hc_real]
      _ = α := by
        ring
  have hk_pos_real : (0 : ℝ) < (k : ℝ) := by
    simpa [hk_cast] using hα_pos
  have hk_pos : 0 < k := by
    exact_mod_cast hk_pos_real
  have hk_mul_coord : ∀ i : Fin n, k * z i = w i := by
    -- Replace the real same-ray scalar with its integral value on each coordinate.
    intro i
    have hi_real : (k : ℝ) * (z i : ℝ) = (w i : ℝ) := by
      simpa [hk_cast] using hα_coord i
    exact_mod_cast hi_real
  have hk_dvd_w : k ∣ Finset.univ.gcd (fun i : Fin n ↦ w i) := by
    -- Every coordinate of `w` is a multiple of `k`, so the gcd is also a multiple of `k`.
    refine Finset.dvd_gcd ?_
    intro i hi
    exact ⟨z i, (hk_mul_coord i).symm⟩
  have hk_dvd_one : k ∣ (1 : ℤ) := by
    simpa [hw_gcd_int] using hk_dvd_w
  have hk_eq_one : k = 1 := by
    exact Int.eq_one_of_dvd_one hk_pos.le hk_dvd_one
  -- Substituting the forced scalar `k = 1` identifies the two primitive generators.
  ext i
  calc
    z i = 1 * z i := by ring
    _ = k * z i := by rw [hk_eq_one]
    _ = w i := hk_mul_coord i

end PrimitiveIntegerVector
