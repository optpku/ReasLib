/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polar
import ReasLib.Analysis.Convex.Polar.Bipolar
import ReasLib.LinearAlgebra.Matrix.DotProduct
import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

/-!
# Unit polars on a product with the real line

The product polar uses the dot product on the vector coordinates plus
the product of the heights, with upper bound one. It is closed and
convex, is invariant under closure of the input set, and commutes with
height reflection.

Taking the product polar twice agrees with the algebraic bipolar. For a
convex set containing the origin, this recovers the closure of the set.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 15.
-/

public section

open scoped Matrix

/-- Reflect a point in a product with `ℝ` by negating its height. -/
@[expose, simp] def Prod.reflectHeight {α : Type*} (p : α × ℝ) : α × ℝ :=
  (p.1, -p.2)

/-- Reflecting the height twice gives the original point. -/
theorem Prod.reflectHeight_involutive {α : Type*} :
    Function.Involutive (Prod.reflectHeight (α := α)) := by
  rintro ⟨x, t⟩
  simp

namespace Set

/-- The one-sided polar of a set in `(Fin n → ℝ) × ℝ` uses the dot product on the
vector coordinates plus the product of the heights, bounded above by one. -/
@[expose] def polarProd {n : ℕ} (C : Set ((Fin n → ℝ) × ℝ)) : Set ((Fin n → ℝ) × ℝ) :=
  {y | ∀ x ∈ C, (x.1 ⬝ᵥ y.1 : ℝ) + x.2 * y.2 ≤ 1}

/-- Membership in the product polar means the pairing with every point of the set
is at most one. -/
theorem mem_polarProd_iff {n : ℕ} {C : Set ((Fin n → ℝ) × ℝ)} {y : (Fin n → ℝ) × ℝ} :
    y ∈ polarProd C ↔ ∀ x ∈ C, (x.1 ⬝ᵥ y.1 : ℝ) + x.2 * y.2 ≤ 1 :=
  Iff.rfl

private def prodPairing {n : ℕ} (x : (Fin n → ℝ) × ℝ) :
    ((Fin n → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun y := (x.1 ⬝ᵥ y.1 : ℝ) + x.2 * y.2
  map_add' y z := by
    change (x.1 ⬝ᵥ (y.1 + z.1) : ℝ) + x.2 * (y.2 + z.2) =
      ((x.1 ⬝ᵥ y.1 : ℝ) + x.2 * y.2) + ((x.1 ⬝ᵥ z.1 : ℝ) + x.2 * z.2)
    rw [dotProduct_add]
    ring
  map_smul' a y := by
    change (x.1 ⬝ᵥ (a • y.1) : ℝ) + x.2 * (a • y.2) =
      a • ((x.1 ⬝ᵥ y.1 : ℝ) + x.2 * y.2)
    rw [dotProduct_smul]
    simp only [smul_eq_mul]
    ring

private theorem continuous_prodPairing {n : ℕ} (x : (Fin n → ℝ) × ℝ) :
    Continuous (prodPairing x) :=
  ((continuous_dotProduct_const x.1).comp continuous_fst).add
    (continuous_const.mul continuous_snd)

/-- The product polar of any set is closed and convex because it is an intersection
of closed linear halfspaces. -/
theorem isClosed_and_convex_polarProd {n : ℕ} (C : Set ((Fin n → ℝ) × ℝ)) :
    IsClosed (polarProd C) ∧ Convex ℝ (polarProd C) := by
  have hEq : polarProd C = ⋂ x : C, prodPairing x ⁻¹' Iic (1 : ℝ) := by
    ext y
    simp only [mem_polarProd_iff, mem_iInter, mem_preimage, mem_Iic, Subtype.forall]
    rfl
  rw [hEq]
  constructor
  · have hIic : IsClosed (Iic (1 : ℝ)) := isClosed_Iic
    apply isClosed_iInter
    intro x
    exact hIic.preimage (continuous_prodPairing x.val)
  · have hIic : Convex ℝ (Iic (1 : ℝ)) := convex_Iic _
    apply convex_iInter
    intro x
    exact hIic.linear_preimage (prodPairing x.val)

/-- Taking the closure of a set leaves its product polar unchanged. -/
theorem polarProd_closure {n : ℕ} (C : Set ((Fin n → ℝ) × ℝ)) :
    polarProd (closure C) = polarProd C := by
  ext y
  simp only [mem_polarProd_iff]
  constructor
  · exact fun hy x hx ↦ hy x (subset_closure hx)
  · intro hy x hx
    have hsubset : C ⊆ prodPairing y ⁻¹' Iic (1 : ℝ) := by
      intro z hz
      change (y.1 ⬝ᵥ z.1 : ℝ) + y.2 * z.2 ≤ 1
      simpa only [dotProduct_comm y.1 z.1, mul_comm y.2 z.2] using hy z hz
    have hle : prodPairing y x ≤ 1 :=
      (closure_minimal hsubset (isClosed_Iic.preimage (continuous_prodPairing y))) hx
    change (y.1 ⬝ᵥ x.1 : ℝ) + y.2 * x.2 ≤ 1 at hle
    simpa only [dotProduct_comm y.1 x.1, mul_comm y.2 x.2] using hle

/-- The product polar commutes with preimages under height reflection. -/
theorem polarProd_preimage_reflectHeight {n : ℕ} (C : Set ((Fin n → ℝ) × ℝ)) :
    polarProd (Prod.reflectHeight ⁻¹' C) = Prod.reflectHeight ⁻¹' polarProd C := by
  ext y
  simp only [mem_preimage, mem_polarProd_iff]
  constructor
  · intro hy x hx
    have hx' : Prod.reflectHeight (Prod.reflectHeight x) ∈ C := by
      rwa [Prod.reflectHeight_involutive]
    have h := hy (Prod.reflectHeight x) hx'
    simpa only [Prod.reflectHeight, neg_mul, mul_neg] using h
  · intro hy x hx
    have h := hy (Prod.reflectHeight x) hx
    simpa only [Prod.reflectHeight, neg_mul, mul_neg, neg_neg] using h

/-- The algebraic bipolar of a set in `(Fin n → ℝ) × ℝ` agrees with the iterated
product polar for the dot-product-plus-height pairing. -/
theorem algebraicBipolar_eq_polarProd_polarProd {n : ℕ}
    (C : Set ((Fin n → ℝ) × ℝ)) :
    {x : (Fin n → ℝ) × ℝ | ∀ φ ∈ polar C, φ x ≤ (1 : ℝ)} = polarProd (polarProd C) := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_polarProd_iff]
  constructor
  · intro hx y hy
    have hφ : prodPairing y ∈ polar C := mem_polar_iff.mpr fun z hz ↦ by
      change (y.1 ⬝ᵥ z.1 : ℝ) + y.2 * z.2 ≤ 1
      simpa only [dotProduct_comm y.1 z.1, mul_comm y.2 z.2] using hy z hz
    exact hx (prodPairing y) hφ
  · intro hx φ hφ
    let y : (Fin n → ℝ) × ℝ := (fun i ↦ φ (Pi.single i 1, 0), φ (0, 1))
    have hrepr (z : (Fin n → ℝ) × ℝ) :
        φ z = (z.1 ⬝ᵥ y.1 : ℝ) + z.2 * y.2 :=
      φ.apply_finProdReal_eq_dotProduct_add_mul z
    have hy : y ∈ polarProd C := mem_polarProd_iff.mpr fun z hz ↦ by
      rw [← hrepr]
      exact mem_polar_iff.mp hφ z hz
    rw [hrepr, dotProduct_comm x.1 y.1, mul_comm x.2 y.2]
    exact hx y hy

/-- The iterated product polar of a convex set containing the origin is its closure. -/
theorem polarProd_polarProd_eq_closure {n : ℕ}
    (C : Set ((Fin n → ℝ) × ℝ)) (hCconv : Convex ℝ C)
    (hC0 : (0 : (Fin n → ℝ) × ℝ) ∈ C) :
    polarProd (polarProd C) = closure C := by
  have hclosed : IsClosed (closure C) := isClosed_closure
  have hconv : Convex ℝ (closure C) := hCconv.closure
  have h0 : (0 : (Fin n → ℝ) × ℝ) ∈ closure C := subset_closure hC0
  calc
    polarProd (polarProd C) = polarProd (polarProd (closure C)) :=
      congrArg polarProd (polarProd_closure C).symm
    _ = {x : (Fin n → ℝ) × ℝ | ∀ φ ∈ polar (closure C), φ x ≤ 1} :=
      (algebraicBipolar_eq_polarProd_polarProd (closure C)).symm
    _ = closure C := section14_bipolar_eq_of_closed_convex hclosed hconv h0

end Set
