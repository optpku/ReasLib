/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.LinearImage
import ReasLib.Analysis.Convex.Conjugate.Indicator
import ReasLib.Analysis.Convex.LinearImage
import ReasLib.Analysis.Convex.Sublevel.RelativeInterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate polars under linear maps

The unit polar of a linear image is the preimage of the original unit
polar under the adjoint map. This follows by moving the linear map
across the dot product.

For a convex set whose closure contains zero, the unit polar of the
linear preimage of that closure is the closure of the adjoint image
of the original unit polar.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

namespace Set

open ERealConvex
open scoped Pointwise

private lemma dotProduct_map_eq_dotProduct_adjoint {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (x : Fin n → ℝ) (yStar : Fin m → ℝ) :
    dotProduct (A (WithLp.toLp 2 x) : Fin m → ℝ) yStar =
      dotProduct x
        ((LinearMap.adjoint A) (WithLp.toLp 2 yStar) : Fin n → ℝ) := by
  have hinner :=
    LinearMap.adjoint_inner_right (A := A) (x := WithLp.toLp 2 x) (y := WithLp.toLp 2 yStar)
  simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hinner.symm

/-- For any coordinate set `C`, the one-sided polar of its linear image under
`A` is the preimage of its polar under the adjoint of `A`. -/
theorem coordinatePolar_image_linearMap {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (C : Set (Fin n → ℝ)) :
    {yStar : Fin m → ℝ |
        ∀ y ∈ Set.image (fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) C,
          (dotProduct y yStar : ℝ) ≤ 1} =
      Set.preimage
        (fun yStar : Fin m → ℝ =>
          (((LinearMap.adjoint :
                    (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ⋆[ℝ]
                      (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
                  A)
              (WithLp.toLp 2 yStar) : Fin n → ℝ))
        {xStar : Fin n → ℝ | ∀ x ∈ C, (dotProduct x xStar : ℝ) ≤ 1} := by
  let Aadj :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((LinearMap.adjoint :
            (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ⋆[ℝ]
              (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
          A)
  ext yStar
  constructor
  · intro hy
    have hy' :
        ∀ x ∈ C,
          (dotProduct x (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ) : ℝ) ≤ 1 := by
      intro x hxC
      have hyx :
          (dotProduct (A (WithLp.toLp 2 x) : Fin m → ℝ) yStar : ℝ) ≤ 1 :=
        hy (A (WithLp.toLp 2 x) : Fin m → ℝ) ⟨x, hxC, rfl⟩
      calc
        (dotProduct x (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ) : ℝ) =
            dotProduct (A (WithLp.toLp 2 x) : Fin m → ℝ) yStar := by
              simpa [Aadj] using
                (dotProduct_map_eq_dotProduct_adjoint
                  (A := A) (x := x) (yStar := yStar)).symm
        _ ≤ 1 := hyx
    simpa [Set.preimage, Aadj] using hy'
  · intro hy
    have hy' :
        ∀ x ∈ C,
          (dotProduct x (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ) : ℝ) ≤ 1 := by
      simpa [Set.preimage, Aadj] using hy
    rintro y ⟨x, hxC, rfl⟩
    have hyx := hy' x hxC
    calc
      (dotProduct (A (WithLp.toLp 2 x) : Fin m → ℝ) yStar : ℝ) =
          dotProduct x (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ) := by
            simpa [Aadj] using
              (dotProduct_map_eq_dotProduct_adjoint
                (A := A) (x := x) (yStar := yStar))
      _ ≤ 1 := hyx

private theorem convexFunction_fiberInfimum {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) :
    ConvexFunction (fun y => fiberInfimum A (fun x => f (x : Fin n → ℝ)) (WithLp.toLp 2 y)) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let e' := EuclideanSpace.equiv (Fin m) ℝ
  have hf' := (convexFunctionOn_univ_iff_is_convex_function f).mp hf
  have hp := is_convex_function_precompose_affineMap hf' e.toLinearMap.toAffineMap
  have hi := is_convex_function_fiberInfimum_linearMap A hp
  exact (convexFunctionOn_univ_iff_is_convex_function _).mpr
    (is_convex_function_precompose_affineMap hi e'.symm.toLinearMap.toAffineMap)

/-- The image of the unit support sublevel lies in the unit sublevel of the fiber infimum. -/
private theorem image_supportSublevel_subset_fiberInfimumSublevel {n m : ℕ}
    (Aadj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (D : Set (Fin m → ℝ)) :
    (fun y : Fin m → ℝ => (Aadj (WithLp.toLp 2 y) : Fin n → ℝ)) ''
        {y | SupportFunction.coordinate D y ≤ (1 : EReal)} ⊆
      {x : Fin n → ℝ | fiberInfimum Aadj
        (fun y => SupportFunction.coordinate D (y : Fin m → ℝ)) (WithLp.toLp 2 x) ≤ 1} := by
  rintro _ ⟨y, hy, rfl⟩
  exact (fiberInfimum_le_of_eq Aadj
    (fun z => SupportFunction.coordinate D (z : Fin m → ℝ))
    (x := WithLp.toLp 2 y) (by simp)).trans hy

private theorem coordinateSupport_zero_le_zero {m : ℕ} (D : Set (Fin m → ℝ)) :
    SupportFunction.coordinate D 0 ≤ 0 := by
  rw [SupportFunction.coordinate_apply]
  refine sSup_le ?_
  rintro _ ⟨x, _, rfl⟩
  simp

/-- The fiber infimum of coordinate support at the origin is at most zero. -/
private theorem support_fiberInfimum_zero_le {n m : ℕ}
    (Aadj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (D : Set (Fin m → ℝ)) :
    fiberInfimum Aadj (fun y => SupportFunction.coordinate D (y : Fin m → ℝ))
      (WithLp.toLp 2 (0 : Fin n → ℝ)) ≤ 0 := by
  exact (fiberInfimum_le_of_eq Aadj
    (fun y => SupportFunction.coordinate D (y : Fin m → ℝ)) (x := 0) (by simp)).trans
      (coordinateSupport_zero_le_zero D)

/-- The unit sublevel of the fiber infimum lies in the closure of the image of the unit support
sublevel. -/
private lemma fiberInfimumSublevel_subset_closure_image_supportSublevel {n m : Nat}
    (Aadj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (D : Set (Fin m → ℝ)) :
    {xStar : Fin n → ℝ |
        fiberInfimum Aadj
          (fun yStar => SupportFunction.coordinate D (yStar : Fin m → ℝ)) (WithLp.toLp 2 xStar) ≤ (1 : EReal)} ⊆
      closure
        (Set.image
          (fun yStar : Fin m → ℝ => (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ))
          {yStar : Fin m → ℝ | SupportFunction.coordinate D yStar ≤ (1 : EReal)}) := by
  classical
  intro xStar hx
  refine Metric.mem_closure_iff.2 ?_
  intro ε hε
  by_cases hx0 : xStar = 0
  · subst hx0
    have hle0 := coordinateSupport_zero_le_zero D
    have hmem :
        (0 : Fin n → ℝ) ∈
          Set.image
            (fun yStar : Fin m → ℝ => (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ))
            {yStar : Fin m → ℝ | SupportFunction.coordinate D yStar ≤ (1 : EReal)} := by
      refine ⟨(0 : Fin m → ℝ), ?_, ?_⟩
      · exact le_trans hle0 (by
          exact_mod_cast (by linarith : (0 : ℝ) ≤ 1))
      · simp
    refine ⟨(0 : Fin n → ℝ), hmem, ?_⟩
    simp [hε]
  ·
    have hxnorm : 0 < ‖xStar‖ := by
      have : xStar ≠ 0 := hx0
      simpa using (norm_pos_iff.mpr this)
    set δ : ℝ := ε / ‖xStar‖ with hδ
    have hδpos : 0 < δ := by
      exact div_pos hε hxnorm
    set t : ℝ := 1 / (1 + δ) with ht
    have htpos : 0 < t := by
      have h1δpos : 0 < 1 + δ := by linarith
      simpa [ht] using (one_div_pos.2 h1δpos)
    have hlt : (1 : EReal) < (1 + δ : EReal) := by
      exact_mod_cast (by linarith : (1 : ℝ) < 1 + δ)
    have hsInf_lt :
        fiberInfimum Aadj
          (fun yStar => SupportFunction.coordinate D (yStar : Fin m → ℝ)) (WithLp.toLp 2 xStar) <
          (1 + δ : EReal) := lt_of_le_of_lt hx hlt
    rw [fiberInfimum] at hsInf_lt
    rcases (sInf_lt_iff).1 hsInf_lt with ⟨z, hzmem, hzlt⟩
    rcases hzmem with ⟨yStar, hyA, rfl⟩
    have hy_le :
        SupportFunction.coordinate D (yStar : Fin m → ℝ) ≤ (1 + δ : EReal) :=
      le_of_lt hzlt
    have hy_bound :
        ∀ x ∈ D, (dotProduct x (yStar : Fin m → ℝ) : ℝ) ≤ 1 + δ := by
      exact
        (SupportFunction.coordinate_le_coe_iff D (yStar : Fin m → ℝ) (1 + δ)).1 hy_le
    have hscaled :
        SupportFunction.coordinate D (t • (yStar : Fin m → ℝ)) ≤ (1 : EReal) := by
      refine
        (SupportFunction.coordinate_le_coe_iff D (t • (yStar : Fin m → ℝ)) 1).2 ?_
      intro x hxD
      have hxle : (dotProduct x (yStar : Fin m → ℝ) : ℝ) ≤ 1 + δ := hy_bound x hxD
      have hdot :
          (dotProduct x (t • (yStar : Fin m → ℝ)) : ℝ) =
            t * dotProduct x (yStar : Fin m → ℝ) := by
        simp [dotProduct_smul, smul_eq_mul, mul_comm]
      have ht_nonneg : 0 ≤ t := le_of_lt htpos
      have hmul : t * dotProduct x (yStar : Fin m → ℝ) ≤ t * (1 + δ) :=
        mul_le_mul_of_nonneg_left hxle ht_nonneg
      have ht_one : t * (1 + δ) = 1 := by
        have h1δne : (1 + δ) ≠ 0 := by linarith
        simp [ht, h1δne]
      calc
        (dotProduct x (t • (yStar : Fin m → ℝ)) : ℝ) =
            t * dotProduct x (yStar : Fin m → ℝ) := hdot
        _ ≤ t * (1 + δ) := hmul
        _ = 1 := ht_one
    have himage :
        (Aadj (WithLp.toLp 2 (t • (yStar : Fin m → ℝ))) : Fin n → ℝ) ∈
          Set.image
            (fun yStar : Fin m → ℝ => (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ))
            {yStar : Fin m → ℝ | SupportFunction.coordinate D yStar ≤ (1 : EReal)} := by
      refine ⟨t • (yStar : Fin m → ℝ), hscaled, rfl⟩
    have hyA' : (Aadj yStar : Fin n → ℝ) = xStar := by
      change Aadj yStar = WithLp.toLp 2 xStar at hyA
      have hyA' := congrArg (fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) hyA
      simpa [WithLp.ofLp_toLp] using hyA'
    have himage_eq :
        (Aadj (WithLp.toLp 2 (t • (yStar : Fin m → ℝ))) : Fin n → ℝ) = t • xStar := by
      simp [map_smul, hyA']
    have hdist_lt : dist (t • xStar) xStar < ε := by
      have hsub :
          t • xStar - xStar = (t - 1) • xStar := by
        simpa using (sub_smul t (1 : ℝ) xStar).symm
      have hdist :
          dist (t • xStar) xStar = |t - 1| * ‖xStar‖ := by
        simp [dist_eq_norm, hsub, norm_smul]
      have htlt : t < 1 := by
        have h1δ : (1 : ℝ) < 1 + δ := by linarith
        have h := one_div_lt_one_div_of_lt (a := (1 : ℝ)) (b := 1 + δ) (by norm_num) h1δ
        simpa [ht] using h
      have h1t : 1 - t = δ * (1 / (1 + δ)) := by
        have h1δne : (1 + δ) ≠ 0 := by linarith
        have haux : 1 - (1 / (1 + δ)) = δ / (1 + δ) := by
          field_simp [h1δne]
          ring
        calc
          1 - t = 1 - (1 / (1 + δ)) := by simp [ht]
          _ = δ / (1 + δ) := haux
          _ = δ * (1 / (1 + δ)) := by
              simp [div_eq_mul_inv]
      have hfrac : (1 / (1 + δ) : ℝ) < 1 := by
        have h1δ : (1 : ℝ) < 1 + δ := by linarith
        have h := one_div_lt_one_div_of_lt (a := (1 : ℝ)) (b := 1 + δ) (by norm_num) h1δ
        simpa using h
      have hmul : δ * (1 / (1 + δ) : ℝ) < δ := by
        have hδpos' : 0 < δ := hδpos
        have h := mul_lt_mul_of_pos_left hfrac hδpos'
        simpa using h
      have habs_lt : |t - 1| < δ := by
        have htle : t - 1 ≤ 0 := by linarith [htlt]
        have habs : |t - 1| = 1 - t := by
          have habs' := abs_of_nonpos htle
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using habs'
        have h1t_lt : 1 - t < δ := by
          simpa [h1t] using hmul
        simpa [habs] using h1t_lt
      have hmul_lt : |t - 1| * ‖xStar‖ < δ * ‖xStar‖ := by
        exact mul_lt_mul_of_pos_right habs_lt hxnorm
      have hδε : δ * ‖xStar‖ = ε := by
        have hxne : ‖xStar‖ ≠ 0 := by exact ne_of_gt hxnorm
        calc
          δ * ‖xStar‖ = (ε / ‖xStar‖) * ‖xStar‖ := by simp [hδ]
          _ = ε := by
              field_simp [hxne]
      have hmul_lt' : |t - 1| * ‖xStar‖ < ε := by
        simpa [hδε] using hmul_lt
      simpa [hdist] using hmul_lt'
    refine ⟨(Aadj (WithLp.toLp 2 (t • (yStar : Fin m → ℝ))) : Fin n → ℝ), himage, ?_⟩
    have hdist_lt' : dist xStar (t • (Aadj yStar : Fin n → ℝ)) < ε := by
      simpa [hyA', dist_comm] using hdist_lt
    simpa using hdist_lt'

/-- Taking the closure of the image of the unit support sublevel gives the closure of the unit
sublevel of the fiber infimum. -/
private lemma closure_image_supportSublevel_eq_closure_fiberInfimumSublevel {n m : Nat}
    (Aadj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (D : Set (Fin m → ℝ)) :
    closure
        (Set.image
          (fun yStar : Fin m → ℝ => (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ))
          {yStar : Fin m → ℝ | SupportFunction.coordinate D yStar ≤ (1 : EReal)}) =
      closure
        {xStar : Fin n → ℝ |
          fiberInfimum Aadj
            (fun yStar => SupportFunction.coordinate D (yStar : Fin m → ℝ)) (WithLp.toLp 2 xStar) ≤ (1 : EReal)} := by
  classical
  apply subset_antisymm
  ·
    refine closure_mono ?_
    exact image_supportSublevel_subset_fiberInfimumSublevel (Aadj := Aadj) (D := D)
  ·
    refine closure_minimal ?_ isClosed_closure
    exact
      fiberInfimumSublevel_subset_closure_image_supportSublevel (Aadj := Aadj) (D := D)

/-- For a convex set whose closure contains zero, the fiber infimum of its coordinate support is
proper convex. -/
private theorem properConvex_support_fiberInfimum_of_zero_mem_closure {n m : ℕ}
    (Aadj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (D : Set (Fin m → ℝ)) (_hD : Convex ℝ D)
    (h0D : (0 : Fin m → ℝ) ∈ closure D) :
    ProperConvexFunctionOn Set.univ
      (fun p => fiberInfimum Aadj
        (fun y => SupportFunction.coordinate D (y : Fin m → ℝ)) (WithLp.toLp 2 p)) := by
  have hs : ConvexFunction (SupportFunction.coordinate D) := by
    rw [← fenchelConjugate_extendedIndicator_eq_coordinate]
    exact (fenchelConjugate_closedConvex (n := m) (f := extendedIndicator D)).2
  refine ⟨convexFunction_fiberInfimum Aadj _ hs, ?_, ?_⟩
  · refine ⟨((0 : Fin n → ℝ), (0 : ℝ)), ?_⟩
    exact ⟨(Set.mem_univ (0 : Fin n → ℝ)), support_fiberInfimum_zero_le Aadj D⟩
  · intro p _
    apply ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero ?_)
    change (0 : EReal) ≤ fiberInfimum Aadj
      (fun y => SupportFunction.coordinate D (y : Fin m → ℝ)) (WithLp.toLp 2 p)
    unfold fiberInfimum
    refine le_sInf ?_
    rintro _ ⟨y, _, rfl⟩
    change 0 ≤ SupportFunction.coordinate D y.ofLp
    rw [← SupportFunction.coordinate_closure D y.ofLp]
    exact SupportFunction.coordinate_nonneg_of_zero_mem h0D _

/-- The global infimum of the fiber infimum of coordinate support is strictly below one for every
set. -/
private theorem iInf_support_fiberInfimum_lt_one {n m : ℕ}
    (Aadj : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (D : Set (Fin m → ℝ)) :
    (⨅ p : Fin n → ℝ, fiberInfimum Aadj
      (fun y => SupportFunction.coordinate D (y : Fin m → ℝ)) (WithLp.toLp 2 p)) < 1 := by
  have h0 : (0 : EReal) < 1 := by
    exact_mod_cast (by norm_num : (0 : ℝ) < 1)
  exact lt_of_le_of_lt ((iInf_le _ (0 : Fin n → ℝ)).trans
    (support_fiberInfimum_zero_le Aadj D)) h0

/-- The support of the linear preimage of a convex set’s closure is the convex-function closure of
the fiber infimum of its support along the adjoint. -/
private theorem coordinateSupport_preimage_eq_adjointImage_closure {n m : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D : Set (Fin m → ℝ)) (hD : Convex ℝ D) :
    SupportFunction.coordinate
        ((fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) ⁻¹' closure D) =
      convexFunctionClosure (fun p => fiberInfimum A.adjoint
        (fun y => SupportFunction.coordinate D (y : Fin m → ℝ)) (WithLp.toLp 2 p)) := by
  classical
  let h : (Fin n → ℝ) → EReal := fun p => fiberInfimum A.adjoint
    (fun y => SupportFunction.coordinate D (y : Fin m → ℝ)) (WithLp.toLp 2 p)
  have hs : ConvexFunction (SupportFunction.coordinate D) := by
    rw [← fenchelConjugate_extendedIndicator_eq_coordinate]
    exact (fenchelConjugate_closedConvex (n := m) (f := extendedIndicator D)).2
  have hc : ConvexFunction h := convexFunction_fiberInfimum A.adjoint _ hs
  have hconj : fenchelConjugate h =
      extendedIndicator
        ((fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) ⁻¹' closure D) := by
    change fenchelConjugate (fun p => fiberInfimum A.adjoint
      (fun y => SupportFunction.coordinate D (y : Fin m → ℝ)) (WithLp.toLp 2 p)) = _
    rw [fenchelConjugate_fiberInfimum, LinearMap.adjoint_adjoint,
      conjugate_support_eq_extendedIndicator_closure D hD]
    funext x
    by_cases hx : (A (WithLp.toLp 2 x)).ofLp ∈ closure D <;>
      simp [extendedIndicator, hx]
  rw [← fenchelConjugate_extendedIndicator_eq_coordinate, ← hconj]
  exact biconjugate_eq_convexFunctionClosure hc

/-- For a convex set `D` whose closure contains zero, the one-sided polar of
the preimage of its closure under `A` is the closure of the image of its polar
under the adjoint of `A`. -/
theorem coordinatePolar_preimage_closure_eq_closure_adjoint_image {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (D : Set (Fin m → ℝ)) (hD : Convex ℝ D) (h0D : (0 : Fin m → ℝ) ∈ closure D) :
    {xStar : Fin n → ℝ |
        ∀ x ∈ Set.preimage (fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) (closure D),
          (dotProduct x xStar : ℝ) ≤ 1} =
      closure
        (Set.image
          (fun yStar : Fin m → ℝ =>
            (((LinearMap.adjoint :
                      (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ⋆[ℝ]
                        (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
                    A)
                (WithLp.toLp 2 yStar) : Fin n → ℝ))
          {yStar : Fin m → ℝ | ∀ y ∈ D, (dotProduct y yStar : ℝ) ≤ 1}) := by
  classical
  let Aadj :
      EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((LinearMap.adjoint :
            (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ⋆[ℝ]
              (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
          A)
  let h : (Fin n → ℝ) → EReal :=
    fun xStar : Fin n → ℝ =>
      fiberInfimum Aadj
        (fun yStar => SupportFunction.coordinate D (yStar : Fin m → ℝ)) (WithLp.toLp 2 xStar)
  have hpolar_preimage :
      {xStar : Fin n → ℝ |
          ∀ x ∈ Set.preimage
                (fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) (closure D),
            (dotProduct x xStar : ℝ) ≤ 1} =
        {xStar : Fin n → ℝ |
          SupportFunction.coordinate
              (Set.preimage
                (fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) (closure D))
              xStar ≤ (1 : EReal)} := by
    exact SupportFunction.coordinate_sublevel_one_eq_polarSet.symm
  have hpolar_D :
      {yStar : Fin m → ℝ | ∀ y ∈ D, (dotProduct y yStar : ℝ) ≤ 1} =
        {yStar : Fin m → ℝ | SupportFunction.coordinate D yStar ≤ (1 : EReal)} :=
    SupportFunction.coordinate_sublevel_one_eq_polarSet.symm
  have hsupport :
      SupportFunction.coordinate
          (Set.preimage
            (fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) (closure D)) =
        convexFunctionClosure h := by
    simpa [Aadj, h] using
      (coordinateSupport_preimage_eq_adjointImage_closure
        (A := A) (D := D) hD)
  have hsublevel :
      {xStar : Fin n → ℝ |
          SupportFunction.coordinate
              (Set.preimage
                (fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) (closure D))
              xStar ≤ (1 : EReal)} =
        {xStar : Fin n → ℝ | convexFunctionClosure h xStar ≤ (1 : EReal)} := by
    ext xStar
    simp [hsupport]
  have hclosure_image :
      closure
          (Set.image
            (fun yStar : Fin m → ℝ => (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ))
            {yStar : Fin m → ℝ | SupportFunction.coordinate D yStar ≤ (1 : EReal)}) =
        closure {xStar : Fin n → ℝ | h xStar ≤ (1 : EReal)} := by
    simpa [Aadj, h] using
      (closure_image_supportSublevel_eq_closure_fiberInfimumSublevel (Aadj := Aadj) (D := D))
  have hclosure_sublevel :
      closure {xStar : Fin n → ℝ | h xStar ≤ (1 : EReal)} =
        {xStar : Fin n → ℝ | convexFunctionClosure h xStar ≤ (1 : EReal)} := by
    have hh :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h := by
      simpa [h] using
        (properConvex_support_fiberInfimum_of_zero_mem_closure
          (Aadj := Aadj) (D := D) hD h0D)
    have hInf : iInf (fun x => h x) < (1 : EReal) := by
      simpa [h] using
        (iInf_support_fiberInfimum_lt_one (Aadj := Aadj) (D := D))
    -- Transport the Euclidean-space closure statement to `Fin n → ℝ` via `WithLp.toLp`.
    let S : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | h (x : Fin n → ℝ) ≤ (1 : EReal)}
    let T : Set (EuclideanSpace ℝ (Fin n)) :=
      {x | convexFunctionClosure h (x : Fin n → ℝ) ≤ (1 : EReal)}
    have hclosure_sublevel' :
        closure S = T := by
      simpa [S, T, realSublevelSet, Set.preimage, Set.Iic] using
        ((properConvexFunction_levelSets_same_closure_ri_dim (f := h) hh
          (α := (1 : ℝ)) hInf).1)
    let e := (EuclideanSpace.equiv (Fin n) ℝ)
    have himage_S :
        (fun x : EuclideanSpace ℝ (Fin n) => (e x : Fin n → ℝ)) '' S =
          {xStar : Fin n → ℝ | h xStar ≤ (1 : EReal)} := by
      ext xStar
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hx
        refine ⟨e.symm xStar, ?_, e.apply_symm_apply xStar⟩
        change h (e (e.symm xStar)) ≤ (1 : EReal)
        rw [e.apply_symm_apply]
        exact hx
    have himage_T :
        (fun x : EuclideanSpace ℝ (Fin n) => (e x : Fin n → ℝ)) '' T =
          {xStar : Fin n → ℝ | convexFunctionClosure h xStar ≤ (1 : EReal)} := by
      ext xStar
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hx
        refine ⟨e.symm xStar, ?_, e.apply_symm_apply xStar⟩
        change convexFunctionClosure h (e (e.symm xStar)) ≤ (1 : EReal)
        rw [e.apply_symm_apply]
        exact hx
    have himage_closure_S :
        (fun x : EuclideanSpace ℝ (Fin n) => (e x : Fin n → ℝ)) '' closure S =
          closure
            ((fun x : EuclideanSpace ℝ (Fin n) => (e x : Fin n → ℝ)) '' S) := by
      simpa using
        (Homeomorph.image_closure (h := e.toHomeomorph) (s := S))
    have himage :=
      congrArg
        (fun s =>
          (fun x : EuclideanSpace ℝ (Fin n) => (e x : Fin n → ℝ)) '' s)
        hclosure_sublevel'
    have hclosure_fun :
        closure {xStar : Fin n → ℝ | h xStar ≤ (1 : EReal)} =
          {xStar : Fin n → ℝ | convexFunctionClosure h xStar ≤ (1 : EReal)} := by
      -- Rewrite the transported equality using the image/closure lemmas above.
      simpa [himage_S, himage_T, himage_closure_S] using himage
    exact hclosure_fun
  have hfinal :
      {xStar : Fin n → ℝ |
          ∀ x ∈ Set.preimage
                (fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) (closure D),
            (dotProduct x xStar : ℝ) ≤ 1} =
        closure
          (Set.image
            (fun yStar : Fin m → ℝ => (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ))
            {yStar : Fin m → ℝ | SupportFunction.coordinate D yStar ≤ (1 : EReal)}) := by
    calc
      {xStar : Fin n → ℝ |
          ∀ x ∈ Set.preimage
                (fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) (closure D),
            (dotProduct x xStar : ℝ) ≤ 1} =
          {xStar : Fin n → ℝ |
            SupportFunction.coordinate
                (Set.preimage
                  (fun x : Fin n → ℝ => (A (WithLp.toLp 2 x) : Fin m → ℝ)) (closure D))
                xStar ≤ (1 : EReal)} := hpolar_preimage
      _ = {xStar : Fin n → ℝ | convexFunctionClosure h xStar ≤ (1 : EReal)} := hsublevel
      _ = closure {xStar : Fin n → ℝ | h xStar ≤ (1 : EReal)} := by
          symm
          exact hclosure_sublevel
      _ =
          closure
            (Set.image
              (fun yStar : Fin m → ℝ => (Aadj (WithLp.toLp 2 yStar) : Fin n → ℝ))
              {yStar : Fin m → ℝ | SupportFunction.coordinate D yStar ≤ (1 : EReal)}) := by
          symm
          exact hclosure_image
  simpa [hpolar_D] using hfinal

end Set
