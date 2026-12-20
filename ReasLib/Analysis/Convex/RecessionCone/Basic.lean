/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Shu Miao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Recession directions of a set

A direction belongs to `Set.rayRecessionCone` when translating any point of the
set by a nonnegative multiple of that direction stays in the set. These
directions form a convex cone containing zero. For a real convex set, it
suffices to check translation by the direction itself, or by any fixed
positive multiple. Linear equivalences transport recession cones.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

@[expose] public section

namespace Set

variable {R E : Type*}

/-- The recession cone of `P` consists of the directions `r` such
that every point of `P` remains in `P` after translation by any nonnegative `R`-multiple of `r`.
-/
def rayRecessionCone (R : Type*) [Zero R] [LE R] {E : Type*} [Add E] [SMul R E]
    (P : Set E) : Set E :=
  {r : E | ∀ ⦃x : E⦄, x ∈ P → ∀ a : R, 0 ≤ a → x + a • r ∈ P}

/-- Membership in `rayRecessionCone R P` unfolds to the defining nonnegative-ray condition. -/
theorem mem_rayRecessionCone_iff
    [Zero R] [LE R] [Add E] [SMul R E]
    {P : Set E} {r : E} :
    r ∈ rayRecessionCone R P ↔
      ∀ ⦃x : E⦄, x ∈ P → ∀ a : R, 0 ≤ a → x + a • r ∈ P := by
  rfl

/-- The zero vector is always a recession direction. -/
lemma zero_mem_rayRecessionCone
    [Zero R] [LE R] [AddMonoid E] [SMulZeroClass R E]
    {P : Set E} :
    (0 : E) ∈ rayRecessionCone R P := by
  rw [mem_rayRecessionCone_iff]
  intro x hx a ha
  rw [smul_zero, add_zero]
  exact hx

/-- Every recession direction of a set containing the origin belongs to the set. -/
theorem rayRecessionCone_subset_of_zero_mem
    [AddCommMonoid E] [Module ℝ E] {C : Set E} (hC0 : (0 : E) ∈ C) :
    rayRecessionCone ℝ C ⊆ C := by
  intro r hr
  simpa only [zero_add, one_smul] using
    (mem_rayRecessionCone_iff.mp hr hC0 1 zero_le_one)

section Pointed

variable [Semiring R] [PartialOrder R] [IsOrderedRing R]
variable [AddCommMonoid E] [Module R E]

/-- Recession directions are closed under nonnegative scalar multiplication. -/
lemma smul_mem_rayRecessionCone
    {P : Set E} {r : E}
    (hr : r ∈ rayRecessionCone R P) {a : R} (ha : 0 ≤ a) :
    a • r ∈ rayRecessionCone R P := by
  rw [mem_rayRecessionCone_iff] at hr ⊢
  intro x hx b hb
  have hba : 0 ≤ b * a := mul_nonneg hb ha
  have hxr : x + (b * a) • r ∈ P := hr hx (b * a) hba
  simpa [smul_smul] using hxr

/-- The recession directions of `P` form a convex cone containing zero, bundled as a
Mathlib `PointedCone` with no requirement of trivial lineality. -/
def rayRecessionPointedCone
    (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {E : Type*} [AddCommMonoid E] [Module R E] (P : Set E) : PointedCone R E where
  carrier := rayRecessionCone R P
  zero_mem' := zero_mem_rayRecessionCone
  add_mem' {r s} hr hs := by
    rw [mem_rayRecessionCone_iff] at hr hs ⊢
    intro x hx a ha
    simpa [smul_add, add_assoc, add_left_comm, add_comm] using hs (hr hx a ha) a ha
  smul_mem' a r hr := by
    simpa using smul_mem_rayRecessionCone hr a.2

end Pointed

end Set

section RealModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A set recedes in direction `y` if `y` is nonzero and every point of the set stays
in the set after translation by any nonnegative multiple of `y`. -/
def Set.RecedesInDirection (C : Set E) (y : E) : Prop :=
  y ≠ 0 ∧ y ∈ Set.rayRecessionCone ℝ C

/-- If `C` is closed under translation by `y`, then all natural-number translates stay in `C`. -/
lemma add_mem_of_add_mem_nat_smul {C : Set E}
    {y : E} (hadd : ∀ x ∈ C, x + y ∈ C) :
    ∀ {x} (_hx : x ∈ C) (m : ℕ), x + (m : ℝ) • y ∈ C := by
  intro x _hx m
  induction m generalizing x with
  | zero =>
      simpa using _hx
  | succ m ih =>
      have hx0 : x ∈ C := _hx
      have hx' : x + (m : ℝ) • y ∈ C := ih hx0
      have hy : x + (m : ℝ) • y + y ∈ C := hadd (x := x + (m : ℝ) • y) hx'
      simpa [Nat.cast_add, add_smul, one_smul, add_assoc] using hy

/-- If `C` is convex and `C + y ⊆ C`, then `y` lies in the recession cone. -/
lemma mem_recessionCone_of_add_mem {C : Set E}
    (hconv : Convex Real C) {y : E}
    (hadd : ∀ x ∈ C, x + y ∈ C) : y ∈ Set.rayRecessionCone ℝ C := by
  rw [Set.mem_rayRecessionCone_iff]
  intro x hx t ht
  by_cases hzero : t = 0
  · simpa [hzero] using hx
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm hzero)
    obtain ⟨m, hm⟩ := exists_nat_ge t
    have hxmy : x + (m : ℝ) • y ∈ C := add_mem_of_add_mem_nat_smul (C := C) hadd hx m
    have hmpos : 0 < (m : ℝ) := lt_of_lt_of_le htpos hm
    have hdivnonneg : 0 ≤ t / (m : ℝ) := div_nonneg ht (le_of_lt hmpos)
    have hdivle : t / (m : ℝ) ≤ (1 : ℝ) :=
      (div_le_one (a := t) (b := (m : ℝ)) hmpos).2 hm
    have hxmem :
        x + (t / (m : ℝ)) • ((m : ℝ) • y) ∈ C :=
      hconv.add_smul_mem hx hxmy ⟨hdivnonneg, hdivle⟩
    have hm0 : (m : ℝ) ≠ 0 := ne_of_gt hmpos
    have hmul : (t / (m : ℝ)) * (m : ℝ) = t := by
      calc
        (t / (m : ℝ)) * (m : ℝ) = t * (m : ℝ) / (m : ℝ) := by
          simp [div_mul_eq_mul_div]
        _ = t := by
          simpa [mul_comm] using (mul_div_cancel_left₀ (b := t) (a := (m : ℝ)) hm0)
    simpa [smul_smul, hmul] using hxmem

/-- A fixed-step translation in a convex set yields a recession direction. -/
lemma mem_recessionCone_of_add_mem_fixed_t
    {C : Set E} (hconv : Convex Real C) {v : E} {t : Real} (ht : 0 < t)
    (hadd : ∀ x ∈ C, x + t • v ∈ C) : v ∈ Set.rayRecessionCone ℝ C := by
  have hstep : t • v ∈ Set.rayRecessionCone ℝ C := mem_recessionCone_of_add_mem hconv hadd
  have hscaled := Set.smul_mem_rayRecessionCone hstep (a := t⁻¹) (inv_nonneg.mpr ht.le)
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hscaled

/-- Characterization of the recession cone via unit translation. -/
lemma Set.rayRecessionCone_eq_add_mem {C : Set E}
    (hconv : Convex Real C) :
    Set.rayRecessionCone ℝ C = { y | ∀ x ∈ C, x + y ∈ C } := by
  ext y
  constructor
  · intro hy x hx
    have hy' := Set.mem_rayRecessionCone_iff.mp hy hx 1 zero_le_one
    simpa using hy'
  · intro hy
    exact mem_recessionCone_of_add_mem (C := C) hconv hy

/-- The recession cone of a convex set is convex. -/
lemma recessionCone_convex {C : Set E}
    (hconv : Convex Real C) : Convex Real (Set.rayRecessionCone ℝ C) :=
  (Set.rayRecessionPointedCone ℝ C).convex

/-- The recession cone of a nonempty convex set `C` is convex, contains zero, and is
stable under positive scaling. It consists exactly of the vectors `y` with `C + y ⊆ C`. -/
theorem recessionCone_convexCone_and_eq {C : Set E}
    (_hC : C.Nonempty) (hconv : Convex Real C) :
    Convex Real (Set.rayRecessionCone ℝ C) ∧
      (∀ y ∈ Set.rayRecessionCone ℝ C, ∀ t : Real, 0 < t → t • y ∈ Set.rayRecessionCone ℝ C) ∧
      (0 : E) ∈ Set.rayRecessionCone ℝ C ∧
      Set.rayRecessionCone ℝ C = { y | ∀ x ∈ C, x + y ∈ C } := by
  refine ⟨recessionCone_convex hconv, ?_, Set.zero_mem_rayRecessionCone,
    Set.rayRecessionCone_eq_add_mem hconv⟩
  intro y hy t ht
  exact Set.smul_mem_rayRecessionCone hy ht.le

end RealModule

/-- Recession cones commute with linear equivalences. -/
lemma Set.rayRecessionCone_image_linearEquiv {E F : Type*} [AddCommGroup E] [Module Real E]
    [AddCommGroup F] [Module Real F] (e : E ≃ₗ[Real] F) (C : Set E) :
    Set.rayRecessionCone ℝ (e '' C) = e '' Set.rayRecessionCone ℝ C := by
  ext y
  constructor
  · intro hy
    have hy' : e.symm y ∈ Set.rayRecessionCone ℝ C := by
      intro x hx t ht
      have hx' : e x ∈ e '' C := ⟨x, hx, rfl⟩
      have hmem : e x + t • y ∈ e '' C := hy hx' t ht
      have hmem' : e (x + t • e.symm y) ∈ e '' C := by
        have hmap : e (x + t • e.symm y) = e x + t • y := by
          simp
        simpa [hmap] using hmem
      rcases hmem' with ⟨x', hx', hx'eq⟩
      have hx'eq' : x' = x + t • e.symm y := e.injective hx'eq
      simpa [hx'eq'] using hx'
    refine ⟨e.symm y, hy', by simp⟩
  · rintro ⟨z, hz, rfl⟩
    intro x hx t ht
    rcases hx with ⟨x', hx', rfl⟩
    have hmem : x' + t • z ∈ C := hz hx' t ht
    refine ⟨x' + t • z, hmem, ?_⟩
    simp
