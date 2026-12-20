/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Algebra.Field.Basic

/-!
# Explicit field axioms

The axioms for a field stated directly over rudimentary additive and multiplicative operations,
their derived algebraic laws, and a construction of a Mathlib `Field`.
A type admits a `Field` exactly when it admits a `Field` whose induced operations satisfy
the explicit axioms.
-/

@[expose] public section FieldAxioms

universe u

/-- The explicit field axioms: addition is commutative, associative, has a zero and additive
inverses, multiplication is commutative, associative, has a one, has multiplicative inverses for
nonzero elements, and multiplication distributes over addition on the left, with `1 ≠ 0`. -/
public structure FieldAxioms (F : Type u) [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F] :
    Prop where
  add_comm : ∀ x y : F, x + y = y + x
  add_assoc : ∀ x y z : F, (x + y) + z = x + (y + z)
  zero_add : ∀ x : F, 0 + x = x
  add_left_neg : ∀ x : F, x + (-x) = 0
  mul_comm : ∀ x y : F, x * y = y * x
  mul_assoc : ∀ x y z : F, (x * y) * z = x * (y * z)
  one_mul : ∀ x : F, (1 : F) * x = x
  mul_inv_cancel : ∀ {x : F}, x ≠ 0 → x * x⁻¹ = (1 : F)
  distrib : ∀ x y z : F, x * (y + z) = x * y + x * z
  one_ne_zero : (1 : F) ≠ (0 : F)

variable (F : Type u)

/-- A Mathlib `Field` instance satisfies the explicit field axioms. -/
public lemma field_axioms_of_field [Field F] : FieldAxioms (F := F) := by
  refine ⟨?add_comm, ?add_assoc, ?zero_add, ?add_left_neg, ?mul_comm, ?mul_assoc,
      ?one_mul, ?mul_inv_cancel, ?distrib, ?one_ne_zero⟩
  · intro x y; exact add_comm x y
  · intro x y z; exact add_assoc x y z
  · intro x; exact zero_add x
  · intro x; simp
  · intro x y; exact mul_comm x y
  · intro x y z; exact mul_assoc x y z
  · intro x; exact one_mul x
  · intro x hx; simpa using (mul_inv_cancel₀ (a := x) hx)
  · intro x y z; simpa using (mul_add x y z)
  · exact one_ne_zero

/-- The explicit field axioms imply that adding zero on the right is the identity. -/
public lemma FieldAxioms.add_zero [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x : F) : x + 0 = x := by
  have := h.zero_add x
  simpa [h.add_comm x 0] using this

/-- The explicit field axioms imply that multiplying by one on the right is the identity. -/
public lemma FieldAxioms.mul_one [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x : F) : x * (1 : F) = x := by
  have := h.one_mul x
  simpa [h.mul_comm x 1] using this

/-- The explicit field axioms imply right distributivity. -/
public lemma FieldAxioms.right_distrib [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x y z : F) :
    (x + y) * z = x * z + y * z := by
  calc
    (x + y) * z = z * (x + y) := by simp [h.mul_comm]
    _ = z * x + z * y := h.distrib _ _ _
    _ = x * z + y * z := by
      simp [h.mul_comm]

/-- The explicit field axioms imply that multiplying by zero on the right gives zero. -/
public lemma FieldAxioms.mul_zero [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x : F) : x * (0 : F) = 0 := by
  have hzero : x * 0 + -(x * 0) = x * 0 + x * 0 + -(x * 0) := by
    have hx0 : x * 0 = x * 0 + x * 0 := by
      have := h.distrib x 0 0
      simpa [h.zero_add] using this
    simpa using congrArg (fun t => t + -(x * 0)) hx0
  have hleft : x * 0 + -(x * 0) = 0 := by simpa using h.add_left_neg (x * 0)
  have hright : x * 0 + x * 0 + -(x * 0) = x * 0 := by
    calc
      x * 0 + x * 0 + -(x * 0) = x * 0 + (x * 0 + -(x * 0)) := by
        simpa using h.add_assoc (x * 0) (x * 0) (-(x * 0))
      _ = x * 0 + 0 := by simp [h.add_left_neg]
      _ = x * 0 := by simp [h.add_zero]
  have : 0 = x * 0 := by
    calc
      0 = x * 0 + x * 0 + -(x * 0) := by
        calc
          0 = x * 0 + -(x * 0) := by simpa [eq_comm] using hleft
          _ = x * 0 + x * 0 + -(x * 0) := hzero
      _ = x * 0 := hright
  simpa [eq_comm] using this

/-- The explicit field axioms imply that multiplying by zero on the left gives zero. -/
public lemma FieldAxioms.zero_mul [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) (x : F) : (0 : F) * x = 0 := by
  calc
    (0 : F) * x = x * 0 := h.mul_comm _ _
    _ = 0 := FieldAxioms.mul_zero (F := F) (h := h) x

/-- Construct a `Field` instance from the explicit field axioms. -/
public noncomputable def field_structure_from_axioms [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) : Field F := by
  classical
  -- First, build the commutative-ring structure from the axioms.
  let h_neg_add_cancel : ∀ a : F, -a + a = (0 : F) := by
    intro a
    calc
      (-a) + a = a + (-a) := by simpa using (h.add_comm (-a) a)
      _ = 0 := h.add_left_neg a
  -- Local instance justification (proof-local temporary data): CommRing built from the explicit FieldAxioms operations is required as the ambient typeclass input of `Field.ofIsUnitOrEqZero` and must remain local.
  letI commRing : CommRing F :=
    CommRing.ofMinimalAxioms (R := F) (add_assoc := h.add_assoc) (zero_add := h.zero_add)
      (neg_add_cancel := h_neg_add_cancel) (mul_assoc := h.mul_assoc) (mul_comm := h.mul_comm)
      (one_mul := h.one_mul) (left_distrib := h.distrib)
  -- Nontriviality follows from `1 ≠ 0`.
  -- Local instance justification (proof-local temporary data): Nontriviality derives from the explicit axiom one_ne_zero and is the `[Nontrivial R]` premise of `Field.ofIsUnitOrEqZero`; keep it local.
  haveI : Nontrivial F := ⟨⟨1, 0, h.one_ne_zero⟩⟩
  -- Every element is either a unit or zero, thanks to the given inverse axiom.
  have h_units : ∀ a : F, IsUnit a ∨ a = 0 := by
    intro a
    by_cases ha : a = 0
    · right; exact ha
    · left
      refine ⟨⟨a, a⁻¹, ?h₁, ?h₂⟩, rfl⟩
      · exact h.mul_inv_cancel ha
      · calc
          a⁻¹ * a = a * a⁻¹ := h.mul_comm _ _
          _ = 1 := h.mul_inv_cancel ha
  -- Turn this into a field structure.
  exact Field.ofIsUnitOrEqZero (R := F) h_units

/-- The explicit field axioms give rise to a `Field` instance. -/
public lemma field_of_field_axioms [Add F] [Mul F] [Zero F] [One F] [Neg F] [Inv F]
    (h : FieldAxioms (F := F)) : Nonempty (Field F) := by
  exact ⟨field_structure_from_axioms (F := F) h⟩

/-- A type admits a `Field` structure if and only if it admits a `Field` structure whose
induced operations satisfy the explicit field axioms. -/
public theorem field_iff_field_axioms :
    (∃ inst : Field F, (by let _ : Field F := inst; exact FieldAxioms (F := F))) ↔
      Nonempty (Field F) := by
  classical
  constructor
  · rintro ⟨inst, _⟩
    exact ⟨inst⟩
  · intro h
    rcases h with ⟨hField⟩
    refine ⟨hField, ?_⟩
    let _ : Field F := hField
    exact field_axioms_of_field (F := F)

end FieldAxioms
