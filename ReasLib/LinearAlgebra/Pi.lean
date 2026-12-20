/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Real.Basic

/-!
# Linear maps on coordinate spaces

Reindexing a family of vectors along an equivalence gives a linear equivalence.
For a finite family of pairs, one linear map retains all first coordinates and
sums the second coordinates. A real linear functional on a finite coordinate
space is determined by its values on the coordinate basis.

The module also describes vectors supported on a prescribed set. If the
coordinates on a set sum to zero, their contribution can be written using
differences of coordinate basis vectors with a common index in that set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Sections 4, 6, and 9.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 7.1 and 7.7.
-/

@[expose] public section

/-- On functions with a constant module codomain, forward reindexing evaluates the original
function at the inverse image of the index. -/
@[simp] lemma piCongrLeft_apply_const {R M ι ι' : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (e : ι' ≃ ι) (f : ι' → M) (i : ι) :
    LinearEquiv.piCongrLeft (R := R) (φ := fun _ : ι => M) e f i = f (e.symm i) := by
  simp [LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft']

/-- The inverse reindexing of functions with a constant module codomain evaluates the original
function at the forward image of the index. -/
@[simp] lemma piCongrLeft_symm_apply_const {R M ι ι' : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (e : ι' ≃ ι) (f : ι → M) (i : ι') :
    (LinearEquiv.piCongrLeft (R := R) (φ := fun _ : ι => M) e).symm f i = f (e i) := by
  simp [LinearEquiv.piCongrLeft, LinearEquiv.piCongrLeft']

open scoped BigOperators

section

variable {R ι M N : Type*} [Semiring R] [Fintype ι]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The linear map that retains the first coordinates of a finite family of pairs and sums
its second coordinates. -/
noncomputable def LinearMap.piFstSumSnd :
    (ι → M × N) →ₗ[R] (ι → M) × N := by
  classical
  exact (LinearMap.pi fun i => (LinearMap.fst R M N).comp (LinearMap.proj i)).prod
    (LinearMap.lsum R (fun _ : ι => M × N) ℕ fun _ => LinearMap.snd R M N)

/-- The first output is the family of first coordinates and the second output is the sum of
the second coordinates. -/
@[simp] theorem LinearMap.piFstSumSnd_apply (x : ι → M × N) :
    LinearMap.piFstSumSnd (R := R) x = (fun i => (x i).1, ∑ i, (x i).2) := by
  classical
  apply Prod.ext
  · rfl
  · simp [LinearMap.piFstSumSnd]

end

/-- A real linear functional on a finite coordinate space is the sum of the
coordinates multiplied by its values on the standard basis vectors. -/
lemma LinearMap.pi_apply_eq_sum_mul_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (ι → ℝ) →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    A x = ∑ i, x i * A (fun j => if j = i then 1 else 0) := by
  simpa only [smul_eq_mul, eq_comm] using A.pi_apply_eq_sum_univ x

section SupportRestriction

variable {V : Type}

/-- The vectors supported on `S` are those that vanish on every coordinate outside `S`. -/
def zero_outside (S : Finset V) : Set (V → ℝ) :=
  {x | ∀ v, v ∉ S → x v = 0}

/-- Membership in `zero_outside S` means that all coordinates outside `S` vanish. -/
theorem mem_zero_outside_iff
    (S : Finset V) (x : V → ℝ) :
    x ∈ zero_outside S ↔ ∀ v, v ∉ S → x v = 0 :=
  Iff.rfl

end SupportRestriction

/-- A vector whose coordinates sum to zero on `E` decomposes into
anchored basis differences on `E` together with the free outside coordinates. -/
theorem Finset.eq_sum_smul_single_sub_add_sum_smul_single {n : ℕ}
    (E : Finset (Fin n))
    {j₀ : Fin n}
    (hj₀ : j₀ ∈ E)
    (x : Fin n → ℝ)
    (hzero : E.sum x = 0) :
    x =
      Finset.sum (E.erase j₀) (fun i ↦ x i • (Pi.single i (1 : ℝ) - Pi.single j₀ 1)) +
        Finset.sum (Finset.univ \ E) (fun i ↦ x i • Pi.single i 1) := by
  let inside : Fin n → ℝ :=
    Finset.sum (E.erase j₀) (fun i ↦ x i • (Pi.single i (1 : ℝ) - Pi.single j₀ 1))
  let outside : Fin n → ℝ :=
    Finset.sum (Finset.univ \ E) (fun i ↦ x i • Pi.single i 1)
  change x = inside + outside
  ext m
  change x m = inside m + outside m
  by_cases hmE : m ∈ E
  · by_cases hmj₀ : m = j₀
    · subst m
      have hout : outside j₀ = 0 := by
        dsimp [outside]
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hiE : i ∉ E := (Finset.mem_sdiff.mp hi).2
        have hji : j₀ ≠ i := fun h ↦ hiE (h.symm ▸ hj₀)
        simp [Pi.smul_apply, hji]
      have hsum_erase : (E.erase j₀).sum x + x j₀ = 0 := by
        simpa [hzero] using (E.sum_erase_add x hj₀)
      have hxj₀ : x j₀ = -((E.erase j₀).sum x) :=
        eq_neg_of_add_eq_zero_right hsum_erase
      have hinside : inside j₀ = -((E.erase j₀).sum x) := by
        dsimp [inside]
        rw [Finset.sum_apply]
        calc
          Finset.sum (E.erase j₀) (fun i ↦ (((x i) •
            ((Pi.single i (1 : ℝ) - Pi.single j₀ 1 : Fin n → ℝ))) j₀))
              = Finset.sum (E.erase j₀) (fun i ↦ -x i) := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  have hij₀ : i ≠ j₀ := (Finset.mem_erase.mp hi).1
                  simp [Pi.smul_apply, hij₀, sub_eq_add_neg]
          _ = -((E.erase j₀).sum x) := by
                simp
      rw [hout, add_zero, hinside]
      simp [hxj₀]
    · have hmErase : m ∈ E.erase j₀ := by
        simp [hmE, hmj₀]
      have hout : outside m = 0 := by
        dsimp [outside]
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hiE : i ∉ E := (Finset.mem_sdiff.mp hi).2
        have hmi : m ≠ i := fun h ↦ hiE (h ▸ hmE)
        simp [Pi.smul_apply, hmi]
      have hinside : inside m = x m := by
        dsimp [inside]
        rw [Finset.sum_apply]
        rw [Finset.sum_eq_single_of_mem m hmErase]
        · simp [Pi.smul_apply, Pi.sub_apply, hmj₀]
        · intro i hi him
          have hi_ne_j₀ : i ≠ j₀ := (Finset.mem_erase.mp hi).1
          simp [Pi.smul_apply, Pi.sub_apply, him, hmj₀]
      rw [hout, add_zero, hinside]
  · have hinside : inside m = 0 := by
      dsimp [inside]
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero ?_
      intro i hi
      have hiE : i ∈ E := (Finset.mem_erase.mp hi).2
      have hmi : m ≠ i := fun h ↦ hmE (h ▸ hiE)
      have hmj₀ : m ≠ j₀ := fun h ↦ hmE (h ▸ hj₀)
      simp [Pi.smul_apply, Pi.sub_apply, hmi, hmj₀]
    have hm_out : m ∈ Finset.univ \ E := by
      simp [hmE]
    have hout : outside m = x m := by
      dsimp [outside]
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single_of_mem m hm_out]
      · simp [Pi.smul_apply]
      · intro i hi him
        simp [Pi.smul_apply, him]
    rw [hinside, zero_add, hout]
