/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Cone
public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Recession cones of closed convex cones

For a nonempty convex set in a real normed space that is stable under strictly
positive scaling, the recession cone of its closure is the closure itself.
The Euclidean specialization applies to sets whose coordinate image is a
convex cone.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 9.
-/

public section

open scoped Pointwise

/-- Positive scaling in `K` inherited from the cone structure of its coordinate image. -/
private lemma pos_smul_mem_of_IsConvexCone_image_equiv {n : Nat}
    {K : Set (EuclideanSpace Real (Fin n))}
    (hKcone :
      IsConvexCone n
        (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) K)) :
    ∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K := by
  classical
  intro x hx t ht
  let e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n))
  have hx' : e x ∈ Set.image e K := ⟨x, hx, rfl⟩
  have hsmul : t • e x ∈ Set.image e K := hKcone.1 (e x) hx' t ht
  rcases hsmul with ⟨y, hy, hyeq⟩
  have hmap : t • e x = e (t • x) := by
    exact (LinearEquiv.map_smul (e := e.toLinearEquiv) t x).symm
  have hy_eq : y = t • x := by
    apply e.injective
    calc
      e y = t • e x := hyeq
      _ = e (t • x) := hmap
  simpa [hy_eq] using hy

/-- A nonempty set closed under positive scaling has `0` in its closure. -/
lemma zero_mem_closure_of_pos_smul_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E}
    (hKne : K.Nonempty)
    (hsmul : ∀ x ∈ K, ∀ t : Real, 0 < t → t • x ∈ K) :
    (0 : E) ∈ closure K := by
  classical
  rcases hKne with ⟨x, hx⟩
  by_cases hx0 : x = 0
  · simpa [hx0] using (subset_closure hx)
  refine (Metric.mem_closure_iff).2 ?_
  intro ε hε
  let t : Real := ε / (‖x‖ + 1)
  have htpos : 0 < t := by
    have hxpos : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
    exact div_pos hε hxpos
  refine ⟨t • x, hsmul x hx t htpos, ?_⟩
  have hnorm : ‖t • x‖ = t * ‖x‖ := by
    simpa [Real.norm_eq_abs, abs_of_pos htpos] using (norm_smul t x)
  have hxpos : 0 < ‖x‖ + 1 := by linarith [norm_nonneg x]
  have hfrac : ‖x‖ / (‖x‖ + 1) < (1 : Real) := by
    have hlt : ‖x‖ < ‖x‖ + 1 := by linarith
    exact (div_lt_one hxpos).2 hlt
  have hlt : t * ‖x‖ < ε := by
    have ht_eq : t * ‖x‖ = ε * (‖x‖ / (‖x‖ + 1)) := by
      calc
        t * ‖x‖ = (ε / (‖x‖ + 1)) * ‖x‖ := rfl
        _ = ε * ‖x‖ / (‖x‖ + 1) := by
          simpa using (div_mul_eq_mul_div ε (‖x‖ + 1) ‖x‖)
        _ = ε * (‖x‖ / (‖x‖ + 1)) := by
          simp [mul_div_assoc]
    have hlt' : ε * (‖x‖ / (‖x‖ + 1)) < ε * 1 := by
      exact mul_lt_mul_of_pos_left hfrac hε
    calc
      t * ‖x‖ = ε * (‖x‖ / (‖x‖ + 1)) := ht_eq
      _ < ε * 1 := hlt'
      _ = ε := by simp
  have : dist (t • x) 0 < ε := by
    simpa [dist_eq_norm, hnorm] using hlt
  simpa using this

/-- The real-ray recession cone of the closure of a nonempty convex set stable under
positive scaling is the closure itself. -/
theorem Set.rayRecessionCone_closure_eq_of_convex_pos_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hKne : K.Nonempty) (hKconv : Convex ℝ K)
    (hKsmul : ∀ x ∈ K, ∀ t : ℝ, 0 < t → t • x ∈ K) :
    Set.rayRecessionCone ℝ (closure K) = closure K := by
  have hcl_conv : Convex Real (closure K) := hKconv.closure
  have hcl_smul :
      ∀ x ∈ closure K, ∀ t : Real, 0 < t → t • x ∈ closure K := by
    intro x hx t ht
    have hx' : t • x ∈ t • closure K := by
      refine ⟨x, hx, rfl⟩
    have hx'' : t • x ∈ closure (t • K) :=
      (smul_closure_subset (c := t) (s := K)) hx'
    have hsubset : closure (t • K) ⊆ closure K := by
      refine closure_mono ?_
      intro y hy
      rcases hy with ⟨x, hxK, rfl⟩
      exact hKsmul x hxK t ht
    exact hsubset hx''
  have hcl_add :
      ∀ x ∈ closure K, ∀ y ∈ closure K, x + y ∈ closure K := by
    intro x hx y hy
    have hmid : midpoint Real x y ∈ closure K := Convex.midpoint_mem hcl_conv hx hy
    have htwo : (2 : Real) • midpoint Real x y ∈ closure K :=
      hcl_smul _ hmid 2 (by norm_num)
    have hsum : x + y = (2 : Real) • midpoint Real x y := by
      calc
        x + y = midpoint Real x y + midpoint Real x y := by
          simp
        _ = (2 : Real) • midpoint Real x y := by
          simpa using (two_smul Real (midpoint Real x y)).symm
    simpa [hsum] using htwo
  have hzero : (0 : E) ∈ closure K :=
    zero_mem_closure_of_pos_smul_closed (K := K) hKne hKsmul
  have hrec :
      Set.rayRecessionCone ℝ (closure K) =
        { y : E | ∀ x ∈ closure K, x + y ∈ closure K } :=
    Set.rayRecessionCone_eq_add_mem (C := closure K) hcl_conv
  ext y
  constructor
  · intro hy
    have hy' :
        y ∈ { y : E | ∀ x ∈ closure K, x + y ∈ closure K } := by
      simpa [hrec] using hy
    have : 0 + y ∈ closure K := hy' 0 hzero
    simpa using this
  · intro hy
    have hy' : ∀ x ∈ closure K, x + y ∈ closure K := by
      intro x hx
      exact hcl_add x hx y hy
    have :
        y ∈ { y : E | ∀ x ∈ closure K, x + y ∈ closure K } := hy'
    simpa [hrec] using this

/-- The recession cone of the closure of a convex cone is the closure itself. -/
lemma recessionCone_closure_eq_of_convexCone {n : Nat}
    {K : Set (EuclideanSpace Real (Fin n))}
    (hKne : K.Nonempty)
    (hKcone :
      IsConvexCone n
        (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)) K)) :
    Set.rayRecessionCone ℝ (closure K) = closure K := by
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)
  have hKconv : Convex ℝ K := by
    have hpre : Convex ℝ (e ⁻¹' (e '' K)) :=
      hKcone.2.affine_preimage e.toLinearMap.toAffineMap
    rwa [Set.preimage_image_eq K e.injective] at hpre
  exact Set.rayRecessionCone_closure_eq_of_convex_pos_smul hKne hKconv
    (pos_smul_mem_of_IsConvexCone_image_equiv hKcone)
