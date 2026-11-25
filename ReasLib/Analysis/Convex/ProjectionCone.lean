module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Pointed

public section

open scoped Matrix

namespace Matrix

/-- The projection cone of `B` consists of the nonnegative row multipliers annihilating `B`. -/
@[expose] def projectionCone {m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ) : Set (Fin m → ℝ) :=
  {u | 0 ≤ u ∧ u ᵥ* B = 0}

/-- Membership in the projection cone is pointwise nonnegativity and left annihilation of `B`. -/
theorem mem_projectionCone_iff {m p : ℕ} {B : Matrix (Fin m) (Fin p) ℝ} {u : Fin m → ℝ} :
    u ∈ B.projectionCone ↔ 0 ≤ u ∧ u ᵥ* B = 0 :=
  Iff.rfl

/-- The nonnegative row multipliers annihilating `B` form a cone containing zero. -/
@[expose] def projectionPointedCone {m p : ℕ} (B : Matrix (Fin m) (Fin p) ℝ) :
    PointedCone ℝ (Fin m → ℝ) where
  carrier := B.projectionCone
  zero_mem' := mem_projectionCone_iff.mpr ⟨le_rfl, Matrix.zero_vecMul B⟩
  add_mem' := by
    intro u v hu hv
    obtain ⟨hu_nonneg, hu_annihilates⟩ := mem_projectionCone_iff.mp hu
    obtain ⟨hv_nonneg, hv_annihilates⟩ := mem_projectionCone_iff.mp hv
    refine mem_projectionCone_iff.mpr ⟨fun i ↦ add_nonneg (hu_nonneg i) (hv_nonneg i), ?_⟩
    rw [Matrix.add_vecMul, hu_annihilates, hv_annihilates, add_zero]
  smul_mem' := by
    intro a u hu
    obtain ⟨hu_nonneg, hu_annihilates⟩ := mem_projectionCone_iff.mp hu
    change (a : ℝ) • u ∈ B.projectionCone
    refine mem_projectionCone_iff.mpr ⟨fun i ↦ mul_nonneg a.property (hu_nonneg i), ?_⟩
    rw [Matrix.smul_vecMul, hu_annihilates, smul_zero]

/-- The projection cone and its negative intersect only at zero. -/
theorem eq_zero_of_mem_projectionCone_of_neg_mem
    {m p : ℕ} {B : Matrix (Fin m) (Fin p) ℝ} {v : Fin m → ℝ}
    (hv : v ∈ B.projectionCone) (hnegv : -v ∈ B.projectionCone) : v = 0 := by
  obtain ⟨hv_nonneg, _⟩ := mem_projectionCone_iff.mp hv
  obtain ⟨hnegv_nonneg, _⟩ := mem_projectionCone_iff.mp hnegv
  ext i
  exact le_antisymm (neg_nonneg.mp (hnegv_nonneg i)) (hv_nonneg i)

end Matrix
