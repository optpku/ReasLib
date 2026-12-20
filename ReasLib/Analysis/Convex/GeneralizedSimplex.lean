/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yunfei Zhang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Algebra.Module.AffineMap
import ReasLib.Analysis.Convex.FiniteCombination
public import ReasLib.LinearAlgebra.AffineIndependent
public import ReasLib.Analysis.Convex.Homogenization.MixedHull
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Constructions

/-!
# Generalized simplices and skew orthants

A skew orthant is an injective affine image of a nonnegative orthant.
A generalized simplex is a height-one slice of a skew orthant in one
higher dimension. Both constructions give closed sets, and the convex
hull of affinely independent vertices is a generalized simplex.

Every convex set in a finite real coordinate space is the union of the
generalized simplices it contains whose dimension equals the dimension
of its affine span. This also applies to mixed convex hulls.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 17.
-/

public section

/-- A set `O ⊆ ℝⁿ` is an `m`-dimensional (skew) orthant if it is the image of the nonnegative
orthant `ℝ^m_{≥ 0}` under an injective affine map `ℝ^m → ℝⁿ`. -/
@[expose] def IsSkewOrthant (n m : Nat) (O : Set (Fin n → Real)) : Prop :=
  ∃ f : (Fin m → Real) →ᵃ[Real] (Fin n → Real), Function.Injective f ∧ O = f '' Set.Ici (0 : Fin m → ℝ)

/-- An injective affine image of the nonnegative orthant is closed. -/
theorem IsSkewOrthant.isClosed {n m : Nat} {O : Set (Fin n → Real)} :
    IsSkewOrthant n m O → IsClosed O := by
  rintro ⟨f, hf, rfl⟩
  exact (f.isClosedEmbedding_of_injective hf).isClosed_iff_image_isClosed.mp isClosed_Ici

/-- A generalized `m`-dimensional simplex in `ℝⁿ`, modeled via the identification
`x ↦ (1, x) ∈ H = {(1, x) | x ∈ ℝⁿ}` as a slice of an `(m+1)`-dimensional skew orthant in
`ℝ^{n+1}`. -/
@[expose] def IsGeneralizedSimplex (n m : Nat) (S : Set (Fin n → Real)) : Prop :=
  ∃ O : Set (Fin (n + 1) → Real),
    IsSkewOrthant (n + 1) (m + 1) O ∧
      S = (fun x : Fin n → Real => Fin.cases (1 : Real) x) ⁻¹' (O ∩ liftingHyperplane n)

/-- A generalized simplex is closed as the preimage of a closed orthant slice under
the height-one lift `x ↦ (1, x)`. -/
theorem IsGeneralizedSimplex.isClosed {n m : Nat} {S : Set (Fin n → Real)} :
    IsGeneralizedSimplex n m S → IsClosed S := by
  rintro ⟨O, hO, rfl⟩
  exact (hO.isClosed.inter (isClosed_liftingHyperplane n)).preimage
    (Continuous.finCons (continuous_const : Continuous fun _ : Fin n → ℝ => (1 : ℝ)) continuous_id)

open scoped BigOperators

/-- Convex hull of affinely independent vertices is a generalized simplex. -/
lemma AffineIndependent.isGeneralizedSimplex_convexHull_range
    {n d : Nat} {p : Fin (d + 1) → Fin n → ℝ} (hp : AffineIndependent ℝ p) :
    IsGeneralizedSimplex n d (convexHull ℝ (Set.range p)) := by
  classical
  let lift1 : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun x => Fin.cases (1 : ℝ) x
  let v : Fin (d + 1) → Fin (n + 1) → ℝ := fun i => lift1 (p i)
  let f_lin : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    Fintype.linearCombination ℝ v
  let f : (Fin (d + 1) → ℝ) →ᵃ[ℝ] (Fin (n + 1) → ℝ) := f_lin.toAffineMap
  let O : Set (Fin (n + 1) → ℝ) := f '' Set.Ici (0 : Fin (d + 1) → ℝ)
  refine ⟨O, ?_, ?_⟩
  ·
    have hlin : LinearIndependent ℝ v :=
      AffineIndependent.linearIndependent_finCons_one (p := p) hp
    have hf_inj : Function.Injective f := by
      have hlin_inj : Function.Injective f_lin :=
        (LinearIndependent.fintypeLinearCombination_injective (v := v) hlin)
      simpa [f, f_lin] using hlin_inj
    exact ⟨f, hf_inj, rfl⟩
  ·
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc_nonneg, hsum_c, hx_sum⟩ :=
        mem_convexHull_range_iff_exists_barycentric_weights_fintype.mp hx
      symm at hx_sum
      -- show lift1 x in O ∩ liftingHyperplane
      refine ⟨?memO, ?memH⟩
      · refine ⟨c, ?_, ?_⟩
        · change ∀ i, 0 ≤ c i
          exact hc_nonneg
        · -- f c = lift1 x
          ext i
          cases i using Fin.cases with
          | zero =>
              -- coordinate 0: sum of weights
              simp [f, f_lin, v, lift1, Fintype.linearCombination_apply, hsum_c]
          | succ j =>
              have hx_sum' := congrArg (fun v => v j) hx_sum
              have hsucc : (f c) (Fin.succ j) = (∑ i, c i • p i) j := by
                simp [f, f_lin, v, lift1, Fintype.linearCombination_apply]
              simpa [hsucc, lift1] using hx_sum'
      · -- lift1 x is always in the lifting hyperplane
        exact lift1_mem_liftingHyperplane x
    · intro hx
      rcases hx with ⟨hxO, _hxH⟩
      rcases hxO with ⟨c, hc, hc_eq⟩
      have hc_nonneg : ∀ i, 0 ≤ c i := by
        exact hc
      -- compute sum weights from coordinate 0
      have hsum_c : ∑ i, c i = 1 := by
        have h0 : (f c) 0 = 1 := by
          have h0' : (f c) 0 = (lift1 x) 0 := by
            simpa using! congrArg (fun v => v 0) hc_eq
          simpa [lift1] using h0'
        simpa [f, f_lin, v, lift1, Fintype.linearCombination_apply] using h0
      -- compute x as combination
      have hx_sum : ∑ i, c i • p i = x := by
        ext j
        have hsj : (f c) (Fin.succ j) = (lift1 x) (Fin.succ j) := by
          simpa using! congrArg (fun v => v (Fin.succ j)) hc_eq
        simp [f, f_lin, v, lift1, Fintype.linearCombination_apply] at hsj
        simpa [lift1] using hsj
      exact mem_convexHull_range_iff_exists_barycentric_weights_fintype.mpr
        ⟨c, hc_nonneg, hsum_c, hx_sum.symm⟩

/-- A convex set in ℝⁿ is the union of the generalized simplices it contains whose
dimension equals the finrank of the direction of its affine span. -/
theorem convex_eq_sUnion_generalizedSimplex {n : Nat} {C : Set (Fin n → ℝ)}
    (hC : Convex ℝ C) :
    let d := Module.finrank ℝ (affineSpan ℝ C).direction
    C = ⋃₀ {T : Set (Fin n → ℝ) | IsGeneralizedSimplex n d T ∧ T ⊆ C} := by
  classical
  intro d
  ext x
  constructor
  · intro hx
    -- choose an affinely independent simplex through x
    rcases (exists_affineIndependent_through_point (C := C) (x := x) hx) with
      ⟨p, hp0, hpC, hpAI⟩
    let T : Set (Fin n → Real) := convexHull ℝ (Set.range p)
    have hxT : x ∈ T := by
      have hxrange : x ∈ Set.range p := by
        exact ⟨0, hp0⟩
      exact (subset_convexHull ℝ (Set.range p)) hxrange
    have hsubset : T ⊆ C := by
      have hsubset_range : Set.range p ⊆ C := by
        intro y hy
        rcases hy with ⟨i, rfl⟩
        exact hpC i
      exact convexHull_min hsubset_range hC
    have hT_simplex : IsGeneralizedSimplex n d T := by
      -- use affinely independent vertices
      dsimp [T]
      exact AffineIndependent.isGeneralizedSimplex_convexHull_range (p := p) hpAI
    refine Set.mem_sUnion.mpr ?_
    refine ⟨T, ?_, hxT⟩
    exact ⟨hT_simplex, hsubset⟩
  · intro hx
    rcases Set.mem_sUnion.mp hx with ⟨T, hT, hxT⟩
    rcases hT with ⟨_hT_simplex, hsubset⟩
    exact hsubset hxT

/-- The mixed convex hull is the union of its contained generalized simplices of full
affine dimension. -/
theorem mixedConvexHull_eq_sUnion_generalizedSimplex
    {n : Nat} (S₀ S₁ : Set (Fin n → Real)) :
    (let C := mixedConvexHull (n := n) S₀ S₁
      let d := Module.finrank Real (affineSpan Real C).direction
      C = ⋃₀ {T : Set (Fin n → Real) | IsGeneralizedSimplex n d T ∧ T ⊆ C}) := by

  exact convex_eq_sUnion_generalizedSimplex (convex_mixedConvexHull (n := n) S₀ S₁)
