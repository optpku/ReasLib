/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.GradientLimits.InteriorSupport
public import ReasLib.Analysis.Convex.Subdifferential.RayBounds
import ReasLib.Topology.CoordinateBox
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Directional derivatives and support of gradient limits

For a lower semicontinuous proper convex function on a finite-dimensional
coordinate space, consider a direction from an effective-domain point that
enters the interior. The upper directional derivative is either `-∞` or is
attained by pairing the direction with a vector in the closure of the
gradient-limit set. The support function of the closed convex hull of gradient
limits therefore bounds the derivative from above.

The proofs select interior realizers along the ray and extract a convergent
subsequence using coordinate bounds. Bounded gradient limits also ensure that
the hull's support stays below `+∞` in every direction.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970).
-/

public section

open scoped Topology Pointwise

namespace ERealConvex

private theorem rayStep_mem_interior
    {n : Nat} (f : (Fin n → Real) → EReal) (hf : ReasLib.IsJensenProperConvex f)
    {x u : Fin n → Real} {t : Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hxtuInt : x + t • u ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (i : ℕ) :
    x + (t / ((i : Real) + 1)) • u ∈
      interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
  let a : Real := 1 / ((i : Real) + 1)
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hb : 0 ≤ 1 - a := by
    apply sub_nonneg.mpr
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg i))
  have hab : a + (1 - a) = 1 := by ring
  have hcombo := ReasLib.combo_mem_interior_effectiveDomain f hf hx hxtuInt ha hb hab
  have hEq : a • (x + t • u) + (1 - a) • x = x + (t / ((i : Real) + 1)) • u := by
    ext j
    simp only [a, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  exact hEq ▸ hcombo

/-- Along a nonzero ray from a point of the effective domain into its interior, if the
directional derivative at the base point is above negative infinity, interior directional
realizers in the closures of the gradient-limit sets can be chosen with a convergent subsequence. -/
theorem exists_tendsto_subseq_of_ray_realizers
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x u : Fin n → Real} {t : Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hdirNeBot : upperDirectionalDerivativeAt f x u ≠ ⊥)
    (hu0 : u ≠ 0) (ht : 0 < t)
    (hxtuInt : x + t • u ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ∃ qSeq : ℕ → Fin n → Real, ∃ φ : ℕ → ℕ, ∃ q : Fin n → Real,
      (∀ i : ℕ,
        let xi := x + (t / ((i : Real) + 1)) • u
        qSeq i ∈ closure (gradientLimitVectorsAt f xi) ∧
          (((dotProduct (qSeq i) u : Real) : EReal) = upperDirectionalDerivativeAt f xi u)) ∧
      StrictMono φ ∧
      Filter.Tendsto (fun k : ℕ => qSeq (φ k)) Filter.atTop (nhds q) := by
  let domf : Set (Fin n → Real) := effectiveDomain (Set.univ : Set (Fin n → Real)) f
  let z : Fin n → Real := x + t • u
  let xSeq : ℕ → Fin n → Real := fun i => x + (t / ((i : Real) + 1)) • u
  have hxSeqInt (i : ℕ) : xSeq i ∈ interior domf :=
    rayStep_mem_interior f hf hx hxtuInt i
  have hqData :
      ∀ i : ℕ, ∃ q : Fin n → Real,
        q ∈ closure (gradientLimitVectorsAt f (xSeq i)) ∧
          (((dotProduct q u : Real) : EReal) = upperDirectionalDerivativeAt f (xSeq i) u) := by
    intro i
    -- Every interior point on the admissible ray has a support realizer among the closure of the gradient limits.
    exact
      ERealConvex.exists_mem_closure_gradientLimits_attaining_directional
        (f := f) hf hf_closed (hxSeqInt i) u
  choose qSeq hqSeqClosure hqSeqPair using hqData
  have hqSeqSub :
      ∀ i : ℕ,
        dotProductEquiv Real (Fin n) (qSeq i) ∈ subgradientInequalitySet f (xSeq i) := by
    intro i
    -- A closure-gradient witness on an interior fiber is already an actual subgradient there.
    exact
      ERealConvex.mem_subgradientPreimage_of_mem_closure_gradientLimits_of_interior
        (f := f) hf hf_closed (hxSeqInt i) (hqSeqClosure i)
  have hSymmetricComparison :
      ∃ ρ : Real, 0 < ρ ∧
        ∃ vPlus vMinus : Fin n → Fin n → Real,
          (∀ j : Fin n,
            let e : Fin n → Real := Pi.single j (1 : Real)
            z + (ρ / 2) • e ∈ interior domf ∧
              vPlus j ∈
                ((dotProductEquiv Real (Fin n)) ⁻¹'
                  subgradientInequalitySet f (z + (ρ / 2) • e))) ∧
          (∀ j : Fin n,
            let e : Fin n → Real := Pi.single j (1 : Real)
            z - (ρ / 2) • e ∈ interior domf ∧
              vMinus j ∈
                ((dotProductEquiv Real (Fin n)) ⁻¹'
                  subgradientInequalitySet f (z - (ρ / 2) • e))) := by
    -- Freeze one interior comparison box around the endpoint `z = x + t • u`.
    simpa [domf, z] using
      ERealConvex.exists_symmetric_interior_subgradients
        (f := f) hf hxtuInt
  have hCoordinateBox :
      ∃ M : Fin n → Real, ∀ i : ℕ, ∀ j : Fin n, |qSeq i j| ≤ M j := by
    rcases hSymmetricComparison with ⟨ρ, hρpos, _vPlus, _vMinus, hplusInt, hminusInt⟩
    have hplusIntOnly :
        ∀ j : Fin n,
          let e : Fin n → Real := Pi.single j (1 : Real)
          z + (ρ / 2) • e ∈ interior domf := by
      intro j
      exact (hplusInt j).1
    have hminusIntOnly :
        ∀ j : Fin n,
          let e : Fin n → Real := Pi.single j (1 : Real)
          z - (ρ / 2) • e ∈ interior domf := by
      intro j
      exact (hminusInt j).1
    simpa [z] using
      ERealConvex.exists_coordinate_bounds_of_subgradient_ray
        (f := f) hf hf_closed hx ht hxtuInt hdirNeBot hρpos hplusIntOnly hminusIntOnly
        (qSeq := qSeq) (hqSeqSub := by
          intro i
          simpa [xSeq] using hqSeqSub i)
        (hqSeqPair := by
          intro i
          simpa [xSeq] using (hqSeqPair i).symm)
  rcases hCoordinateBox with ⟨M, hM⟩
  have hMnonneg : ∀ j : Fin n, 0 ≤ M j := by
    intro j
    exact le_trans (abs_nonneg (qSeq 0 j)) (hM 0 j)
  rcases
      CoordinateBox.exists_tendsto_subseq_of_abs_le
        qSeq hMnonneg hM with
    ⟨φ, q, hφ, hφTendsto⟩
  -- Once the common coordinate box is available, compactness finishes the subsequence extraction.
  refine ⟨qSeq, φ, q, ?_, hφ, hφTendsto⟩
  intro i
  exact ⟨hqSeqClosure i, hqSeqPair i⟩

/-- For a lower semicontinuous proper convex function at an effective-domain point, if a
positive step in the given direction enters the interior, the upper directional derivative
is either negative infinity or attained by pairing with a point in the closure of the
gradient-limit set at the base point. -/
theorem directional_eq_bot_or_attained_on_admissible_ray
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x u : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hu : ∃ t : Real, 0 < t ∧
      x + t • u ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    upperDirectionalDerivativeAt f x u = ⊥ ∨
      ∃ q : Fin n → Real,
        q ∈ closure (gradientLimitVectorsAt f x) ∧
          (((dotProduct q u : Real) : EReal) = upperDirectionalDerivativeAt f x u) := by
  rcases hu with ⟨t, ht, hxtuInt⟩
  by_cases hu0 : u = 0
  · subst hu0
    -- The zero-direction case is already an interior problem, because the ray hypothesis says `x ∈ int(dom f)`.
    have hxInt : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
      simpa using hxtuInt
    -- Interior directional derivatives are realized by the already-proved interior theorem.
    right
    simpa using
      ERealConvex.exists_mem_closure_gradientLimits_attaining_directional
        (f := f) hf hf_closed hxInt (0 : Fin n → Real)
  · by_cases hbot : upperDirectionalDerivativeAt f x u = ⊥
    · -- On the `⊥` branch there is no real-valued pairing to realize, so this is the correct stop.
      exact Or.inl hbot
    · right
      have hxSeqTendsto :
        Filter.Tendsto
          (fun i : ℕ => x + (t / ((i : Real) + 1)) • u)
          Filter.atTop (nhds x) := by
        have hInvTendsto :
          Filter.Tendsto (fun i : ℕ => (((i : Real) + 1)⁻¹)) Filter.atTop (nhds 0) := by
          simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hScaleTendsto :
          Filter.Tendsto (fun i : ℕ => t / ((i : Real) + 1)) Filter.atTop (nhds 0) := by
          have hMul :
            Filter.Tendsto (fun i : ℕ => t * (((i : Real) + 1)⁻¹))
              Filter.atTop (nhds 0) := by
            simpa using
            (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => t) Filter.atTop (nhds t)).mul
              hInvTendsto
          simpa [div_eq_mul_inv] using hMul
        have hContSmul : Continuous fun s : Real => s • u := by
          fun_prop
        have hSmul :
          Filter.Tendsto (fun i : ℕ => (t / ((i : Real) + 1)) • u)
            Filter.atTop (nhds (0 : Fin n → Real)) := by
          simpa only [Function.comp_def, zero_smul] using hContSmul.continuousAt.tendsto.comp hScaleTendsto
        simpa using tendsto_const_nhds.add hSmul
      rcases
        ERealConvex.exists_tendsto_subseq_of_ray_realizers
          (f := f) hf hf_closed hx hbot hu0 ht hxtuInt with
        ⟨qSeq, φ, q, hqData, hφ, hqTendsto⟩
      have hxSubseqTendsto :
        Filter.Tendsto
          (fun k : ℕ => x + (t / (((φ k : ℕ) : Real) + 1)) • u)
          Filter.atTop (nhds x) :=
        hxSeqTendsto.comp hφ.tendsto_atTop
      have hqClosure :
        q ∈ closure (gradientLimitVectorsAt f x) := by
        -- The diagonal transport lemma moves the convergent interior witness family back to the
        -- boundary fiber at `x`.
        exact ERealConvex.mem_closure_gradientLimits_of_tendsto f
          (fun k => x + (t / ((φ k : Real) + 1)) • u)
          (fun k => qSeq (φ k)) hxSubseqTendsto hqTendsto (fun k => (hqData (φ k)).1)
      have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
        ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
      have hfConv : ConvexFunction f := by
        simpa [ConvexFunction] using hproper.1
      have hxFinite : f x ≠ ⊤ ∧ f x ≠ ⊥ := by
        constructor
        · exact
            mem_effectiveDomain_imp_ne_top
              (S := (Set.univ : Set (Fin n → Real))) (f := f) hx
        · exact hproper.2.2 x (by simp)
      have hqSubAtX :
        dotProductEquiv Real (Fin n) q ∈ subgradientInequalitySet f x := by
        exact ERealConvex.mem_subgradientPreimage_of_mem_closure_gradientLimits_of_mem_domain
          f hf hf_closed hx hqClosure
      have hqUpper :
        (((dotProduct q u : Real) : EReal)) ≤ upperDirectionalDerivativeAt f x u := by
        -- The transported limit point is already a true subgradient at `x`, so its pairing is
        -- bounded above by the directional derivative there.
        have hminorant :=
          (ERealConvex.directional_subdiff_spec
            f hfConv x hxFinite (dotProductEquiv Real (Fin n) q)).1.1 hqSubAtX
        simpa [dotProductEquiv_apply_apply] using hminorant u
      have hqLower :
        upperDirectionalDerivativeAt f x u ≤ (((dotProduct q u : Real) : EReal)) := by
        exact ERealConvex.directional_le_pairing_limit_of_subgradient_ray f hf hx ht qSeq φ q hφ
          (fun i => ERealConvex.mem_subgradientPreimage_of_mem_closure_gradientLimits_of_interior
            f hf hf_closed (rayStep_mem_interior f hf hx hxtuInt i) (hqData i).1) hqTendsto
      exact ⟨q, hqClosure, le_antisymm hqUpper hqLower⟩

/-- In a direction from an effective-domain point into the interior, the support of the
closed convex hull of gradient limits bounds the upper directional derivative from above. -/
theorem directional_le_gradientLimits_hull_support
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x u : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hu : ∃ t : Real, 0 < t ∧
      x + t • u ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    upperDirectionalDerivativeAt f x u ≤
      SupportFunction.coordinate (closure (convexHull Real (gradientLimitVectorsAt f x))) u := by
  let A : Set (Fin n → Real) := closure (convexHull Real (gradientLimitVectorsAt f x))
  have hdir :=
    ERealConvex.directional_eq_bot_or_attained_on_admissible_ray
      (f := f) hf hf_closed hx hu
  rcases hdir with hbot | hrealizer
  · -- If the directional derivative is `⊥`, the support domination is automatic.
    simpa [hbot] using (bot_le : (⊥ : EReal) ≤ SupportFunction.coordinate A u)
  · rcases hrealizer with ⟨q, hqClosure, hqEq⟩
    have hqMemA : q ∈ A := by
      -- Passing from `closure S(x)` to `cl (conv S(x))` only uses `S(x) ⊆ conv S(x)`.
      exact
        closure_minimal
          (Set.Subset.trans
            (subset_convexHull Real (gradientLimitVectorsAt f x))
            subset_closure)
          isClosed_closure hqClosure
    have hqLe :
        (((dotProduct q u : Real) : EReal)) ≤ SupportFunction.coordinate A u := by
      -- Any specific point of `A` contributes a lower bound to its support function.
      exact SupportFunction.coe_dotProduct_le_coordinate hqMemA
    -- Rewrite the realized pairing as the directional derivative.
    calc
      upperDirectionalDerivativeAt f x u = (((dotProduct q u : Real) : EReal)) := by
        symm
        exact hqEq
      _ ≤ SupportFunction.coordinate A u := hqLe

/-- If the closure of the gradient-limit set at a point is bounded, the support of its
closed convex hull is below positive infinity in every direction. -/
theorem gradientLimits_hull_support_ne_top_of_isBounded
    {n : Nat} (f : (Fin n → Real) → EReal)
    {x : Fin n → Real}
    (hBdd : Bornology.IsBounded (closure (gradientLimitVectorsAt f x))) :
    ∀ y : Fin n → Real,
      SupportFunction.coordinate (closure (convexHull Real (gradientLimitVectorsAt f x))) y ≠ ⊤ := by
  let S : Set (Fin n → Real) := gradientLimitVectorsAt f x
  have hSbdd : Bornology.IsBounded S := hBdd.subset subset_closure
  have hHullBdd : Bornology.IsBounded (convexHull Real S) := by
    -- Convex hulls preserve boundedness in finite-dimensional normed spaces.
    simpa using (isBounded_convexHull (s := S)).2 hSbdd
  have hClosedHullBdd : Bornology.IsBounded (closure (convexHull Real S)) := hHullBdd.closure
  intro y
  exact SupportFunction.coordinate_ne_top_of_isBounded hClosedHullBdd y

/-- A gradient-limit vector at an effective-domain point `x` pairs with `z - x` at most
as much as a supporting slope at `z` does, for a lower semicontinuous proper convex function. -/
theorem gradientLimit_pairing_le_subgradient_pairing
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    (hf_closed : LowerSemicontinuous f)
    {x z g v : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hg : g ∈ gradientLimitVectorsAt f x)
    (hv :
      v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f z)) :
    dotProduct (z - x) g ≤ dotProduct (z - x) v := by
  -- First move the gradient-limit witness into the boundary subdifferential at `x`.
  have hgSub :
      g ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
    exact
      ERealConvex.mem_subgradientPreimage_of_mem_closure_gradientLimits_of_mem_domain
        (f := f) hf hf_closed hx (subset_closure hg)
  -- Then apply monotonicity between the subgradients at `x` and `z`.
  have hmono :
      0 ≤ dotProduct (z - x) (v - g) :=
    ERealConvex.subgradientPreimage_monotone_pairing
      (f := f) hf hgSub hv
  -- Rewriting the pairing of a difference isolates the target term.
  have hmono' :
      0 ≤ dotProduct (z - x) v - dotProduct (z - x) g := by
    simpa [dotProduct_sub] using hmono
  linarith

end ERealConvex
