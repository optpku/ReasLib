/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul

/-! Coordinate models for mixed-integer optimization. -/

public section

/-- The ambient mixed real space `ℝ^n × ℝ^p` for mixed-integer points. -/
abbrev MixedRealPoint (n p : ℕ) := (Fin n → ℝ) × (Fin p → ℝ)

/-- The embedded integer lattice `ℤ^n ⊆ ℝ^n`. -/
def integerVectors (n : ℕ) : Set (Fin n → ℝ) :=
  Set.range (fun z : Fin n → ℤ ↦ Int.cast ∘ z)

namespace IntegerVectorNotation
scoped notation "ℤ^" n:max => integerVectors n
end IntegerVectorNotation
open scoped IntegerVectorNotation

/-- Membership in `ℤ^n` means that the vector is the real coercion of an integer vector. -/
theorem mem_integerVectors_iff
    {n : ℕ} {x : Fin n → ℝ} :
    x ∈ ℤ^n ↔ ∃ z : Fin n → ℤ, x = Int.cast ∘ z := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩

open scoped Matrix in
/-- The dot product of an integral row `c` with a point `x` of the embedded integer
lattice is the real cast of an integer. -/
theorem exists_int_dotProduct_of_mem_integerVectors
    {n : ℕ} {c : Fin n → ℤ} {x : Fin n → ℝ}
    (hx : x ∈ integerVectors n) :
    ∃ z : ℤ, (fun i ↦ (c i : ℝ)) ⬝ᵥ x = (z : ℝ) := by
  obtain ⟨v, rfl⟩ := mem_integerVectors_iff.mp hx
  exact ⟨c ⬝ᵥ v, ((Int.castRingHom ℝ).map_dotProduct c v).symm⟩

/-- A real vector lies in `ℤ^n` exactly when each coordinate is an integer. -/
theorem mem_integerVectors_iff_forall
    {n : ℕ} {x : Fin n → ℝ} :
    x ∈ ℤ^n ↔ ∀ j, x j ∈ Set.range (Int.cast : ℤ → ℝ) := by
  constructor
  · rintro ⟨z, rfl⟩ j
    exact ⟨z j, rfl⟩
  · intro hx
    refine ⟨fun j ↦ Classical.choose (hx j), ?_⟩
    funext j
    exact Classical.choose_spec (hx j)

/-- The embedded integer lattice is
closed under adding two points and subtracting a third. -/
lemma integerVectors_add_sub_mem
    {d : ℕ} {x y z : Fin d → ℝ}
    (hx : x ∈ ℤ^d) (hy : y ∈ ℤ^d) (hz : z ∈ ℤ^d) :
    x + y - z ∈ ℤ^d := by
  rcases (mem_integerVectors_iff.mp hx) with ⟨u, rfl⟩
  rcases (mem_integerVectors_iff.mp hy) with ⟨v, rfl⟩
  rcases (mem_integerVectors_iff.mp hz) with ⟨w, rfl⟩
  -- Integer addition and subtraction can now be performed before coercing coordinatewise.
  refine mem_integerVectors_iff.mpr ⟨fun k ↦ u k + v k - w k, ?_⟩
  funext k
  simp

/-- An integral point remains
integral after an integral dilation about an integral basepoint. -/
lemma integerVectors_natDilation_mem
    {d : ℕ} {p x : Fin d → ℝ} (hp : p ∈ ℤ^d) (hx : x ∈ ℤ^d) (n : ℕ) :
    p + (n : ℝ) • (x - p) ∈ ℤ^d := by
  rcases (mem_integerVectors_iff.mp hp) with ⟨u, rfl⟩
  rcases (mem_integerVectors_iff.mp hx) with ⟨v, rfl⟩
  -- The dilated point has the integer representative `u + n • (v - u)`.
  refine mem_integerVectors_iff.mpr ⟨fun k ↦ u k + (n : ℤ) * (v k - u k), ?_⟩
  funext k
  simp

/-- The embedded nonnegative integer lattice `ℤ_+^q = ℤ^q ∩ ℝ_+^q ⊆ ℝ^q`. -/
@[expose] def nonnegativeIntegerVectors (q : ℕ) : Set (Fin q → ℝ) :=
  ℤ^q ∩ Set.Ici (0 : Fin q → ℝ)

namespace NonnegativeIntegerVectorNotation

scoped notation "ℤ_+^" n:max => nonnegativeIntegerVectors n

end NonnegativeIntegerVectorNotation

open scoped NonnegativeIntegerVectorNotation

/-- Membership in `ℤ_+^q` is exactly membership in `ℤ^q` together with coordinatewise
nonnegativity. -/
theorem mem_nonnegativeIntegerVectors_iff
    {q : ℕ}
    {r : Fin q → ℝ} :
    r ∈ ℤ_+^q ↔
      r ∈ ℤ^q ∧ 0 ≤ r :=
  Iff.rfl

/-- A real vector lies in `ℤ_+^q` exactly when each coordinate is a nonnegative integer. -/
theorem mem_nonnegativeIntegerVectors_iff_forall
    {q : ℕ}
    {r : Fin q → ℝ} :
    r ∈ ℤ_+^q ↔
      ∀ i, r i ∈ Set.range (Int.cast : ℤ → ℝ) ∧ 0 ≤ r i := by
  constructor
  · intro hr
    rcases mem_nonnegativeIntegerVectors_iff.mp hr with ⟨hr_int, hr_nonneg⟩
    intro i
    exact ⟨(mem_integerVectors_iff_forall.mp hr_int) i, hr_nonneg i⟩
  · intro h
    exact (mem_nonnegativeIntegerVectors_iff).2
      ⟨(mem_integerVectors_iff_forall).2 (fun i ↦ (h i).1), fun i ↦ (h i).2⟩

/-- Membership in `ℤ_+^q` means being the real-valued coercion of a nonnegative integer vector. -/
theorem mem_nonnegativeIntegerVectors_iff_exists
    {q : ℕ}
    {r : Fin q → ℝ} :
    r ∈ ℤ_+^q ↔
      ∃ z : Fin q → ℕ, r = Nat.cast ∘ z := by
  constructor
  · rintro ⟨hr_int, hr_nonneg⟩
    rcases (mem_integerVectors_iff.mp hr_int) with ⟨z, rfl⟩
    refine ⟨fun i ↦ Int.toNat (z i), ?_⟩
    funext i
    have hzi_nonneg : 0 ≤ z i := by
      have hri : (0 : ℝ) ≤ (z i : ℝ) := by
        simpa using hr_nonneg i
      exact (Int.cast_nonneg_iff).1 hri
    change (z i : ℝ) = (Int.toNat (z i) : ℝ)
    exact_mod_cast (Int.toNat_of_nonneg hzi_nonneg).symm
  · rintro ⟨z, rfl⟩
    refine ⟨?_, ?_⟩
    · refine (mem_integerVectors_iff).2 ⟨fun i ↦ (z i : ℤ), ?_⟩
      funext i
      simp
    · exact fun i ↦ Nat.cast_nonneg (z i)

/-- Every embedded nonnegative integer vector is, in particular, an embedded integer vector. -/
theorem nonnegativeIntegerVectors_subset_integerVectors {q : ℕ} :
    ℤ_+^q ⊆ (ℤ^q : Set (Fin q → ℝ)) := by
  intro r hr
  exact (mem_nonnegativeIntegerVectors_iff.mp hr).1

/-- A real number in the image of the integers is at most zero or at least one. -/
theorem real_int_nonpos_or_one_le
    {r : ℝ} (hr : r ∈ Set.range (Int.cast : ℤ → ℝ)) :
    r ≤ 0 ∨ 1 ≤ r := by
  rcases hr with ⟨z, rfl⟩
  by_cases hz : z ≤ 0
  · left
    exact_mod_cast hz
  · right
    have hz' : 1 ≤ z := by
      simpa using (Int.add_one_le_iff.mpr (lt_of_not_ge hz))
    exact_mod_cast hz'

/-- The embedded mixed-integer lattice `ℤ^n × ℝ^p` inside `MixedRealPoint n p`, with an integral
`x`-block and an arbitrary real `y`-block. -/
def mixed_integer_lattice (n p : ℕ) : Set (MixedRealPoint n p) :=
  {xy | ∃ z : Fin n → ℤ, xy.1 = Int.cast ∘ z}

namespace MixedIntegerNotation
scoped notation:max "ℤ^" n:max "×ℝ^" p:max => mixed_integer_lattice n p
end MixedIntegerNotation
open scoped MixedIntegerNotation

/-- Membership in `ℤ^n × ℝ^p` means that the integer block is the real coercion of an integer
vector. -/
theorem mem_mixed_integer_lattice_exists_iff
    {n p : ℕ} {xy : MixedRealPoint n p} :
    xy ∈ (ℤ^n×ℝ^p) ↔ ∃ z : Fin n → ℤ, xy.1 = Int.cast ∘ z := by
  rfl

/-- Membership in `ℤ^n × ℝ^p` is equivalent to integrality of the first block. -/
theorem mem_mixed_integer_lattice_iff
    {n p : ℕ} {xy : MixedRealPoint n p} :
    xy ∈ (ℤ^n×ℝ^p) ↔ xy.1 ∈ ℤ^n := by
  rw [mem_mixed_integer_lattice_exists_iff, mem_integerVectors_iff]

section

variable {n p : ℕ}

/-- The mixed-integer points of `P` are the members of `P` whose `x`-block is integral. -/
@[expose] def mixed_integer_points (P : Set (MixedRealPoint n p)) : Set (MixedRealPoint n p) :=
  P ∩ (ℤ^n×ℝ^p)

/-- Membership in `mixed_integer_points P` means membership in `P` together with integrality of
the `x`-block. -/
theorem mem_mixed_integer_points_iff
    {P : Set (MixedRealPoint n p)}
    {xy : MixedRealPoint n p} :
    xy ∈ mixed_integer_points P ↔ xy ∈ P ∧ xy ∈ (ℤ^n×ℝ^p) :=
  Iff.rfl

end

/-- The projection onto the real `x`-block of the mixed-integer points of
`P ⊆ ℝ^q × ℝ^(n+p)`, where the second block is decomposed as `(x, y)`. -/
@[expose] def mixed_integer_x_projection
    {n p q : ℕ} (P : Set (MixedRealPoint q (n + p))) : Set (Fin n → ℝ) :=
  (fun wz : MixedRealPoint q (n + p) ↦ fun i ↦ wz.2 (Fin.castAdd p i)) '' mixed_integer_points P

/-- Membership in `mixed_integer_x_projection P` means that `x` extends to some auxiliary real
variables `y` and auxiliary integer variables `z` whose combined mixed-space point belongs to `P`.
-/
theorem mem_mixed_integer_x_projection_iff
    {n p q : ℕ}
    {P : Set (MixedRealPoint q (n + p))}
    {x : Fin n → ℝ} :
    x ∈ mixed_integer_x_projection P ↔
      ∃ y : Fin p → ℝ, ∃ z : Fin q → ℤ,
        ((fun j ↦ (z j : ℝ)), Fin.append x y) ∈ P := by
  rw [mixed_integer_x_projection]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases (mem_mixed_integer_points_iff).1 hw with ⟨hP, hw⟩
    rcases mem_mixed_integer_lattice_exists_iff.mp hw with ⟨z, hz⟩
    refine ⟨fun j ↦ w.2 (Fin.natAdd n j), z, ?_⟩
    have hw₂ :
        Fin.append (fun i ↦ w.2 (Fin.castAdd p i)) (fun j ↦ w.2 (Fin.natAdd n j)) = w.2 :=
      Fin.append_castAdd_natAdd
    have hpair :
        ((fun j ↦ (z j : ℝ)),
            Fin.append (fun i ↦ w.2 (Fin.castAdd p i)) (fun j ↦ w.2 (Fin.natAdd n j))) = w := by
      apply Prod.ext
      · funext j
        exact congrFun hz.symm j
      · exact hw₂
    rwa [hpair]
  · rintro ⟨y, z, hP⟩
    refine ⟨((fun j ↦ (z j : ℝ)), Fin.append x y), ?_, ?_⟩
    · refine (mem_mixed_integer_points_iff).2 ⟨hP, ?_⟩
      exact mem_mixed_integer_lattice_exists_iff.mpr ⟨z, rfl⟩
    · funext i
      simp

section

variable {n : ℕ}

/-- A coefficient vector for the mixed-integer index set `I` is integral on the coordinates in
`I` and vanishes on the continuous-variable coordinates. -/
@[expose] def IsMixedIntegerCoefficient
    (I : Finset (Fin n))
    (α : Fin n → ℝ) : Prop :=
  (∀ j : Fin n, j ∈ I → ∃ z : ℤ, α j = (z : ℝ)) ∧
    ∀ j : Fin n, j ∉ I → α j = 0

/-- `IsMixedIntegerCoefficient I α` unfolds to integrality on `I` and vanishing outside `I`. -/
theorem isMixedIntegerCoefficient_iff
    (I : Finset (Fin n))
    (α : Fin n → ℝ) :
    IsMixedIntegerCoefficient I α ↔
      (∀ j : Fin n, j ∈ I → ∃ z : ℤ, α j = (z : ℝ)) ∧
        ∀ j : Fin n, j ∉ I → α j = 0 :=
  Iff.rfl

namespace IsMixedIntegerCoefficient

/-- A mixed-integer coefficient vector is integral on the coordinates indexed by `I`. -/
theorem exists_int
    {I : Finset (Fin n)}
    {α : Fin n → ℝ}
    (hα : IsMixedIntegerCoefficient I α)
    {j : Fin n}
    (hj : j ∈ I) :
    ∃ z : ℤ, α j = (z : ℝ) :=
  hα.1 j hj

/-- A mixed-integer coefficient vector vanishes on the coordinates outside `I`. -/
theorem eq_zero_of_not_mem
    {I : Finset (Fin n)}
    {α : Fin n → ℝ}
    (hα : IsMixedIntegerCoefficient I α)
    {j : Fin n}
    (hj : j ∉ I) :
    α j = 0 :=
  hα.2 j hj

end IsMixedIntegerCoefficient

end

end

public section

open scoped Matrix

/-- The linear objective `(x, y) ↦ c ⬝ᵥ x + h ⬝ᵥ y` on the ambient mixed space. -/
def mixed_linear_objective
    {n p : ℕ}
    (c : Fin n → ℝ) (h : Fin p → ℝ) (xy : MixedRealPoint n p) : ℝ :=
  c ⬝ᵥ xy.1 + h ⬝ᵥ xy.2

/-- Unfolding equation for `mixed_linear_objective`. -/
theorem mixed_linear_objective_def
    {n p : ℕ}
    (c : Fin n → ℝ) (h : Fin p → ℝ) (xy : MixedRealPoint n p) :
    mixed_linear_objective c h xy = c ⬝ᵥ xy.1 + h ⬝ᵥ xy.2 := by
  rfl

namespace MixedRealPoint

/-- The dot product of the concatenated coefficient and point vectors equals the mixed
linear objective, the sum of the dot products on the two coordinate blocks. -/
theorem append_dotProduct_eq_mixed_linear_objective
    {n p : ℕ}
    (c : Fin n → ℝ) (g : Fin p → ℝ) (xy : MixedRealPoint n p) :
    (Fin.append c g) ⬝ᵥ Fin.appendEquiv n p xy = mixed_linear_objective c g xy := by
  simp [mixed_linear_objective_def, dotProduct, Fin.sum_univ_add, Fin.appendEquiv]

/-- The set of values attained by the mixed linear objective with coefficients `c` and `h`
on the set `P'`, given by the image of `P'` under that objective. -/
@[expose] def objectiveValues
    {n p : ℕ}
    (P' : Set (MixedRealPoint n p))
    (c : Fin n → ℝ) (h : Fin p → ℝ) : Set ℝ :=
  mixed_linear_objective c h '' P'

/-- A value belongs to `objectiveValues P' c h` exactly when the mixed linear objective
with coefficients `c` and `h` attains that value at some point of `P'`. -/
theorem mem_objectiveValues_iff
    {n p : ℕ} {P' : Set (MixedRealPoint n p)}
    {c : Fin n → ℝ} {h : Fin p → ℝ} {r : ℝ} :
    r ∈ objectiveValues P' c h ↔ ∃ xy ∈ P', mixed_linear_objective c h xy = r :=
  Iff.rfl

end MixedRealPoint

section

open scoped Pointwise

variable {n : ℕ}

/-- Translating a point by an integral vector preserves integrality. -/
theorem mem_integerVectors_translate_iff
    (a : Fin n → ℤ) (x : Fin n → ℝ) :
    (fun j ↦ x j + (a j : ℝ)) ∈ integerVectors n ↔ x ∈ integerVectors n := by
  -- Coordinatewise, adding an integral vector just shifts each integer witness.
  rw [mem_integerVectors_iff_forall, mem_integerVectors_iff_forall]
  constructor
  · intro hx j
    rcases hx j with ⟨z, hz⟩
    refine ⟨z - a j, ?_⟩
    calc
      ((z - a j : ℤ) : ℝ) = (z : ℝ) - (a j : ℝ) := by simp
      _ = (x j + (a j : ℝ)) - (a j : ℝ) := by rw [hz]
      _ = x j := by simp
  · intro hx j
    rcases hx j with ⟨z, hz⟩
    refine ⟨z + a j, ?_⟩
    calc
      ((z + a j : ℤ) : ℝ) = (z : ℝ) + (a j : ℝ) := by simp
      _ = x j + (a j : ℝ) := by rw [hz]

/-- Translating a set by an integral vector translates its integral
points exactly. -/
theorem integral_points_translate_eq
    (a : Fin n → ℤ) (P : Set (Fin n → ℝ)) :
    ((fun j ↦ (a j : ℝ)) +ᵥ P) ∩ integerVectors n =
      (fun j ↦ (a j : ℝ)) +ᵥ (P ∩ integerVectors n) := by
  -- Unfold set translation and transport the integer-point condition through the translation.
  ext x
  constructor
  · rintro ⟨hx, hxInt⟩
    rw [Set.mem_vadd_set] at hx
    rcases hx with ⟨y, hyP, rfl⟩
    rw [Set.mem_vadd_set]
    refine ⟨y, ?_, rfl⟩
    refine ⟨hyP, ?_⟩
    have hyInt :
        (fun j ↦ y j + (a j : ℝ)) ∈ integerVectors n := by
      simpa [Pi.vadd_def, vadd_eq_add, Pi.add_def, add_comm] using hxInt
    exact (mem_integerVectors_translate_iff a y).1 hyInt
  · intro hx
    rw [Set.mem_vadd_set] at hx
    rcases hx with ⟨y, ⟨hyP, hyInt⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Set.mem_vadd_set]
      exact ⟨y, hyP, rfl⟩
    · have hxInt :
          (fun j ↦ y j + (a j : ℝ)) ∈ integerVectors n :=
        (mem_integerVectors_translate_iff a y).2 hyInt
      simpa [Pi.vadd_def, vadd_eq_add, Pi.add_def, add_comm] using hxInt

end
/-- Mixed-integer points are contained in the ambient mixed polyhedron. -/
lemma mixed_integer_points_subset {n p : ℕ}
    {P : Set (MixedRealPoint n p)} :
    mixed_integer_points P ⊆ P := by
  intro xy hxy
  exact (mem_mixed_integer_points_iff).1 hxy |>.1

/-- Nonemptiness of the mixed-integer set gives a feasible base point of
the ambient mixed polyhedron. -/
lemma nonempty_of_mixed_integer_points_nonempty {n p : ℕ}
    {P : Set (MixedRealPoint n p)}
    (hS_nonempty : Set.Nonempty (mixed_integer_points P)) :
    Set.Nonempty P := by
  rcases hS_nonempty with ⟨xy, hxy⟩
  exact ⟨xy, mixed_integer_points_subset hxy⟩

/-- With zero integer coordinates, taking mixed-integer points does not
change the set. -/
lemma mixed_integer_points_eq_self_zero_integer_block
    {k : ℕ} (Q : Set (MixedRealPoint 0 k)) :
    mixed_integer_points Q = Q := by
  ext xy
  constructor
  · intro hxy
    exact (mem_mixed_integer_points_iff).1 hxy |>.1
  · intro hxy
    refine (mem_mixed_integer_points_iff).2 ⟨hxy, ?_⟩
    rw [mem_mixed_integer_lattice_iff, mem_integerVectors_iff]
    refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
    funext i
    exact Fin.elim0 i

/-- Adding a natural multiple of an integral vector preserves
`integerVectors`. -/
lemma integerVectors_add_nat_smul_of_integral
    {k : ℕ} {x : Fin k → ℝ}
    (hx : x ∈ integerVectors k)
    (z : Fin k → ℤ)
    (m : ℕ) :
    (fun i : Fin k ↦ x i + (m : ℝ) * (z i : ℝ)) ∈ integerVectors k := by
  rcases (mem_integerVectors_iff (x := x)).1 hx with ⟨a, ha⟩
  refine (mem_integerVectors_iff (x := fun i : Fin k ↦ x i + (m : ℝ) * (z i : ℝ))).2 ?_
  refine ⟨fun i ↦ a i + (m : ℤ) * z i, ?_⟩
  ext i
  simp [ha, mul_comm, mul_left_comm, mul_assoc, add_comm, add_left_comm, add_assoc]

/-- Filtering a finite family to its nonempty mixed-integer components
does not change the union. -/
lemma iUnion_nonempty_mixed_integer_components_eq_iUnion
    {n p k : ℕ}
    (P : Fin k → Set (MixedRealPoint n p)) :
    (⋃ i : {j : Fin k // Set.Nonempty (mixed_integer_points (P j))},
      mixed_integer_points (P i.1)) =
      ⋃ i : Fin k, mixed_integer_points (P i) := by
  rw [Set.iUnion_subtype]
  simp only [Set.iUnion_nonempty_self]

end
