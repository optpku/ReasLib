/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
public import Mathlib.Algebra.NoZeroSMulDivisors.Defs
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Geometry.Euclidean.Projection
import ReasLib.Analysis.InnerProductSpace.OrthogonalProjection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# The Douglas–Rachford operator

For two self-maps `T₁` and `T₂`, the Douglas–Rachford operator is the average
of the identity and the composition of their reflectors `2Tᵢ - Id`. It has the
same fixed points as this composition and is firmly nonexpansive when both
maps are firmly nonexpansive.

When `T₁` is an affine orthogonal projector, the fixed points are exactly
where the two maps agree. For a linear subspace, the operator also splits into
the projection of `T₂ x` onto the subspace and the projection of `x - T₂ x`
onto its orthogonal complement.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapter 4.
-/

public section

open SubtypeFirmness EuclideanGeometry
open scoped InnerProductSpace

universe u

section

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- The Douglas--Rachford combination `T₁ (2T₂ - Id) + Id - T₂` of two self-maps. -/
@[expose] def douglasRachford (T₁ T₂ : H → H) : H → H :=
  fun x ↦ T₁ ((2 : ℝ) • T₂ x - x) + x - T₂ x

/-- The Douglas--Rachford operator acts by `x ↦ T₁ (2 • T₂ x - x) + x - T₂ x`. -/
theorem douglasRachford_apply (T₁ T₂ : H → H) (x : H) :
    douglasRachford T₁ T₂ x = T₁ ((2 : ℝ) • T₂ x - x) + x - T₂ x := by
  rfl

end

namespace DouglasRachford

section

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- For any self-maps `T₁` and `T₂`, the reflector of
`T = T₁ (2T₂ - Id) + Id - T₂` is the composition `(2T₁ - Id) ∘ (2T₂ - Id)`. -/
theorem reflection_eq_comp
    {T₁ T₂ : H → H} :
    (fun x ↦ (2 : ℝ) • douglasRachford T₁ T₂ x - x) =
      (fun x ↦ (2 : ℝ) • T₁ x - x) ∘ fun x ↦ (2 : ℝ) • T₂ x - x := by
  funext x
  simp only [Function.comp_apply, douglasRachford_apply, two_smul]
  abel_nf

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Douglas--Rachford operator associated to firmly nonexpansive `T₁`
and `T₂` is firmly nonexpansive. -/
theorem firmlyNonexpansive
    {T₁ T₂ : H → H}
    (hT₁ : FirmlyNonexpansive T₁) (hT₂ : FirmlyNonexpansive T₂) :
    FirmlyNonexpansive (douglasRachford T₁ T₂) := by
  rw [firmlyNonexpansive_iff_lipschitzWith_reflection, reflection_eq_comp]
  have hR₁ :
      LipschitzWith 1 (fun x ↦ (2 : ℝ) • T₁ x - x) :=
    firmlyNonexpansive_iff_lipschitzWith_reflection.1 hT₁
  have hR₂ :
      LipschitzWith 1 (fun x ↦ (2 : ℝ) • T₂ x - x) :=
    firmlyNonexpansive_iff_lipschitzWith_reflection.1 hT₂
  simpa only [mul_one] using hR₁.comp hR₂

end

section

variable {H : Type u} [AddCommGroup H] [Module ℝ H] [NoZeroSMulDivisors ℝ H]

/-- A self-map and its reflector `x ↦ 2 • T x - x` have the same fixed points. -/
private lemma fixedPoints_reflection_eq
    (T : H → H) :
    Function.fixedPoints (fun x ↦ (2 : ℝ) • T x - x) = Function.fixedPoints T := by
  ext y
  constructor
  · intro hy
    rw [Function.mem_fixedPoints_iff] at hy ⊢
    change (2 : ℝ) • T y - y = y at hy
    have hzero : (2 : ℝ) • (T y - y) = 0 := by
      calc
        (2 : ℝ) • (T y - y) = (2 : ℝ) • T y - (2 : ℝ) • y := by
          rw [smul_sub]
        _ = ((2 : ℝ) • T y - y) - y := by
          rw [two_smul ℝ y]
          abel
        _ = 0 := by
          rw [hy, sub_self]
    rcases smul_eq_zero.mp hzero with htwo | hsub
    · norm_num at htwo
    · exact sub_eq_zero.mp hsub
  · intro hy
    rw [Function.mem_fixedPoints_iff] at hy ⊢
    change T y = y at hy
    rw [hy]
    simp [two_smul]

/-- For any self-maps `T₁` and `T₂`, the fixed points of the
Douglas--Rachford operator coincide with the fixed points of the composed reflected maps
`(2T₁ - Id) ∘ (2T₂ - Id)`. -/
theorem fixedPoints_eq_fixedPoints_reflection_comp
    {T₁ T₂ : H → H} :
    Function.fixedPoints (douglasRachford T₁ T₂) =
      Function.fixedPoints ((fun x ↦ (2 : ℝ) • T₁ x - x) ∘ fun x ↦ (2 : ℝ) • T₂ x - x) := by
  calc
    Function.fixedPoints (douglasRachford T₁ T₂) =
        Function.fixedPoints (fun x ↦ (2 : ℝ) • douglasRachford T₁ T₂ x - x) := by
          symm
          exact fixedPoints_reflection_eq _
    _ =
        Function.fixedPoints ((fun x ↦ (2 : ℝ) • T₁ x - x) ∘ fun x ↦ (2 : ℝ) • T₂ x - x) := by
          rw [reflection_eq_comp]

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `T₁` is the orthogonal projection onto an affine subspace `A`, then
the fixed points of the corresponding Douglas--Rachford operator are exactly the points where
`T₁` and `T₂` agree. -/
theorem fixedPoints_affineProjection
    {A : AffineSubspace ℝ H} [Nonempty A] [A.direction.HasOrthogonalProjection] {T₂ : H → H} :
    Function.fixedPoints
        (douglasRachford (fun x ↦ (orthogonalProjection A x : H)) T₂) =
      {x : H | (orthogonalProjection A x : H) = T₂ x} := by
  ext x
  rw [Function.mem_fixedPoints_iff]
  change
    douglasRachford (fun z ↦ (orthogonalProjection A z : H)) T₂ x = x ↔
      (orthogonalProjection A x : H) = T₂ x
  constructor
  · intro hx
    have hproj : (orthogonalProjection A ((2 : ℝ) • T₂ x - x) : H) = T₂ x := by
      have hdx : (orthogonalProjection A ((2 : ℝ) • T₂ x - x) : H) + x - T₂ x = x := by
        simpa [douglasRachford] using hx
      have hsub : (orthogonalProjection A ((2 : ℝ) • T₂ x - x) : H) + x = T₂ x + x := by
        exact sub_eq_iff_eq_add'.mp hdx
      exact add_right_cancel hsub
    have hchar :
        T₂ x ∈ (A : Set H) ∧ ((2 : ℝ) • T₂ x - x) - T₂ x ∈ A.directionᗮ := by
      exact EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem.mp hproj
    refine EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem.2 ?_
    rcases hchar with ⟨hyA, horth⟩
    refine ⟨hyA, ?_⟩
    have hneg : -(((2 : ℝ) • T₂ x - x) - T₂ x) ∈ A.directionᗮ := Submodule.neg_mem _ horth
    rwa [show -(((2 : ℝ) • T₂ x - x) - T₂ x) = x - T₂ x by
      rw [two_smul]
      abel] at hneg
  · intro hx
    have hxchar : T₂ x ∈ (A : Set H) ∧ x - T₂ x ∈ A.directionᗮ := by
      exact EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem.mp hx
    have hproj : (orthogonalProjection A ((2 : ℝ) • T₂ x - x) : H) = T₂ x := by
      refine EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem.2 ?_
      rcases hxchar with ⟨hyA, horth⟩
      refine ⟨hyA, ?_⟩
      have hneg : -(x - T₂ x) ∈ A.directionᗮ := Submodule.neg_mem _ horth
      rwa [show -(x - T₂ x) = ((2 : ℝ) • T₂ x - x) - T₂ x by
        rw [two_smul]
        abel] at hneg
    simp [douglasRachford, hproj]

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- With first map the orthogonal projector onto `K`, the Douglas--Rachford operator is
`x ↦ P_K (T₂ x) + P_{Kᗮ} (x - T₂ x)`, where `P_{Kᗮ}` projects onto the orthogonal complement. -/
theorem starProjection_apply (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    (T₂ : H → H) (x : H) :
    douglasRachford K.starProjection T₂ x =
      K.starProjection (T₂ x) + Kᗮ.starProjection (x - T₂ x) := by
  rw [douglasRachford_apply, K.starProjection_orthogonal_val]
  simp only [two_smul, map_sub, map_add]
  abel

/-- If `V` is a closed linear subspace of a real Hilbert space and `T₂` is firmly nonexpansive,
then the Douglas--Rachford operator associated to the orthogonal projector onto `V` and `T₂`
is firmly nonexpansive. Its fixed points are exactly the points where the projector and `T₂`
agree. -/
theorem starProjection_spec [CompleteSpace H] (V : ClosedSubmodule ℝ H)
    {T₂ : H → H} (hT₂ : FirmlyNonexpansive T₂) :
    FirmlyNonexpansive (douglasRachford V.starProjection T₂) ∧
      Function.fixedPoints (douglasRachford V.starProjection T₂) =
        {x : H | V.starProjection x = T₂ x} := by
  refine ⟨firmlyNonexpansive (firmlyNonexpansive_starProjection V.toSubmodule) hT₂, ?_⟩
  ext x
  rw [Function.mem_fixedPoints_iff, douglasRachford_apply]
  change V.toSubmodule.starProjection ((2 : ℝ) • T₂ x - x) + x - T₂ x = x ↔
    V.toSubmodule.starProjection x = T₂ x
  rw [sub_eq_iff_eq_add', add_left_inj]
  rw [V.toSubmodule.starProjection_eq_iff_mem_and_sub_mem_orthogonal ((2 : ℝ) • T₂ x - x),
    V.toSubmodule.starProjection_eq_iff_mem_and_sub_mem_orthogonal x]
  have hresidual : ((2 : ℝ) • T₂ x - x) - T₂ x = -(x - T₂ x) := by
    rw [two_smul]
    abel
  rw [hresidual, Submodule.neg_mem_iff]

end

end DouglasRachford
