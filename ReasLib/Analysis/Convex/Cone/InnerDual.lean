/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import ReasLib.Analysis.InnerProductSpace.ProdL2

/-!
# Inner dual cones under reflection

In the Euclidean product with a real coordinate, reflection negates the Euclidean
coordinate and fixes the real one. Taking the inner dual of a set commutes with
preimage under this reflection. The identity uses the fact that the reflection is
an involution and can be moved from one argument of the inner product to the other.
-/

public section

open scoped RealInnerProductSpace

/-- The inner dual of a set pulled back by Euclidean reflection is the
pullback of its inner dual by the same reflection. -/
lemma innerDual_preimage_signflip {n : ℕ}
    (A : Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))) :
    (ProperCone.innerDual
        (E := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))
        ((fun p => WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2)) ⁻¹' A) :
        Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))) =
      (fun p => WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2)) ⁻¹'
        (ProperCone.innerDual
            (E := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)) A :
          Set (WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ))) := by
  classical
  let H₂ := WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)
  let σ₂ : H₂ → H₂ := fun p => WithLp.toLp 2 (- (WithLp.ofLp p).1, (WithLp.ofLp p).2)
  have hσ : ∀ x : H₂, σ₂ (σ₂ x) = x := by
    exact signflip_H2_involutive (n := n)
  ext y
  constructor
  · intro hy
    have hy_mem :
        y ∈ (ProperCone.innerDual (E := H₂) (σ₂ ⁻¹' A) : Set H₂) := by
      simpa [σ₂] using hy
    have hy_mem' : y ∈ ProperCone.innerDual (E := H₂) (σ₂ ⁻¹' A) := by
      simpa using hy_mem
    have hy' : ∀ x ∈ σ₂ ⁻¹' A, 0 ≤ ⟪x, y⟫ := by
      intro x hx
      exact (ProperCone.mem_innerDual (E := H₂) (s := σ₂ ⁻¹' A) (y := y)).1 hy_mem' (x := x) hx
    have hy_inner : σ₂ y ∈ (ProperCone.innerDual (E := H₂) A : Set H₂) := by
      refine (ProperCone.mem_innerDual (E := H₂) (s := A) (y := σ₂ y)).2 ?_
      intro x hx
      have hx' : σ₂ x ∈ σ₂ ⁻¹' A := by
        simpa [Set.preimage, hσ x] using hx
      have hinner : 0 ≤ ⟪σ₂ x, y⟫ := hy' (x := σ₂ x) hx'
      have hinner' : ⟪σ₂ x, y⟫ = ⟪x, σ₂ y⟫ := by
        exact WithLp.inner_neg_fst x y
      simpa [hinner'] using hinner
    change σ₂ y ∈ (ProperCone.innerDual (E := H₂) A : Set H₂)
    exact hy_inner
  · intro hy
    have hy' : σ₂ y ∈ (ProperCone.innerDual (E := H₂) A : Set H₂) := by
      change y ∈ (σ₂ ⁻¹' (ProperCone.innerDual (E := H₂) A : Set H₂))
      exact hy
    refine (ProperCone.mem_innerDual (E := H₂) (s := σ₂ ⁻¹' A) (y := y)).2 ?_
    intro x hx
    have hx' : σ₂ x ∈ A := by
      simpa [Set.preimage, σ₂] using hx
    have hinner : 0 ≤ ⟪σ₂ x, σ₂ y⟫ :=
      (ProperCone.mem_innerDual (E := H₂) (s := A) (y := σ₂ y)).1 hy' (x := σ₂ x) hx'
    have hinner' : ⟪σ₂ x, σ₂ y⟫ = ⟪x, y⟫ := by
      calc
        ⟪σ₂ x, σ₂ y⟫ = ⟪x, σ₂ (σ₂ y)⟫ := WithLp.inner_neg_fst x (σ₂ y)
        _ = ⟪x, y⟫ := by rw [hσ]
    simpa [hinner'] using hinner
