/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.DomainNormals
public import ReasLib.Analysis.Convex.Differentiability
public import ReasLib.Analysis.Convex.ExposedFace
public import ReasLib.Analysis.Convex.Subdifferential.RelativeInteriorSupport
import ReasLib.Analysis.Convex.SubgradientDirectionalDerivative
import ReasLib.Analysis.Convex.SupportFunction.Subgradient
import ReasLib.Analysis.Convex.RecessionCone.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exposed faces of coordinate subdifferentials. -/

@[expose] public section

open Set ReasLib

namespace ERealConvex

/-- The coordinate supporting slopes at `x` maximizing the pairing with `y`. -/
def subdifferentialNormalFaceAt {n : ℕ} (f : (Fin n → ℝ) → EReal) (x y : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {p | dotProductEquiv ℝ (Fin n) p ∈ subgradientInequalitySet f x ∧
    ∀ z : Fin n → ℝ, dotProductEquiv ℝ (Fin n) z ∈ subgradientInequalitySet f x →
      dotProduct y (z - p) ≤ 0}

/-- The normal face is the maximizing set of the linear functional determined by the direction. -/
theorem normalFace_eq_maximizers {n : ℕ} (f : (Fin n → ℝ) → EReal) (x y : Fin n → ℝ) :
    subdifferentialNormalFaceAt f x y =
      maximizers (dotProductEquiv ℝ (Fin n) ⁻¹' subgradientInequalitySet f x)
        (dotProductEquiv ℝ (Fin n) y) := by
  ext p
  rw [mem_maximizers_iff]
  simp only [subdifferentialNormalFaceAt, mem_setOf_eq, Set.mem_preimage,
    dotProductEquiv_apply_apply, dotProduct_sub, sub_nonpos]

/-- Positive rescaling of a direction leaves its normal face unchanged. -/
theorem normalFace_pos_smul {n : ℕ} (f : (Fin n → ℝ) → EReal)
    {x y : Fin n → ℝ} {a : ℝ} (ha : 0 < a) :
    subdifferentialNormalFaceAt f x (a • y) = subdifferentialNormalFaceAt f x y := by
  ext p
  have hmul (r : ℝ) : a * r ≤ 0 ↔ r ≤ 0 := by
    calc
      a * r ≤ 0 ↔ a * r ≤ a * 0 := by rw [mul_zero]
      _ ↔ r ≤ 0 := mul_le_mul_iff_right₀ ha
  simp only [subdifferentialNormalFaceAt, mem_setOf_eq, smul_dotProduct, smul_eq_mul, hmul]

/-- At an interior point of the effective domain the coordinate supporting slopes are
nonempty and bounded. -/
theorem subgradientPreimage_nonempty_bounded_of_interior
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f)
    {x : Fin n → ℝ} (hx : x ∈ interior (effectiveDomain Set.univ f)) :
    ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x).Nonempty ∧
      Bornology.IsBounded ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  obtain ⟨hsub, hb⟩ :=
    ((subdifferential_domain_spec f (ReasLib.properConvexFunctionOn_univ_of_jensen f hf) x).2.2.1).2 hx
  exact ⟨(dotProductEquiv ℝ (Fin n)).surjective.nonempty_preimage.mpr hsub, hb⟩

private theorem directional_preimage_eq_normalFace {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f) {x : Fin n → ℝ}
    (hx : x ∈ interior (effectiveDomain Set.univ f)) (y : Fin n → ℝ) :
    (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet
      (upperDirectionalDerivativeAt f x) y = subdifferentialNormalFaceAt f x y := by
  have hp := ReasLib.properConvexFunctionOn_univ_of_jensen f hf
  have hfin : f x ≠ ⊤ ∧ f x ≠ ⊥ := ⟨mem_effectiveDomain_imp_ne_top (interior_subset hx), hf.1.1 x⟩
  have hspec := (directional_subdiff_spec f hp.1 x hfin (dotProductEquiv ℝ (Fin n) 0)).2
  have hri : x ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ f) := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior hx
  have hsupport := funext (upperDirectionalDerivativeAt_eq_support_of_mem_ri f hp hri)
  ext p
  rw [hsupport, normalFace_eq_maximizers, mem_maximizers_iff]
  exact (SupportFunction.coordinate_subgradient_iff_isMax _
    (subgradientPreimage_nonempty_bounded_of_interior f hf hx).1 hspec.1 hspec.2.1 y p).trans
      (by simp only [Set.mem_preimage, dotProductEquiv_apply_apply, dotProduct_comm y])

private theorem directional_convex_finite {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f)
    {x : Fin n → ℝ} (hx : x ∈ interior (effectiveDomain Set.univ f)) :
    ConvexFunction (upperDirectionalDerivativeAt f x) ∧
      interior (finite_domain (upperDirectionalDerivativeAt f x)) = Set.univ := by
  have hp := ReasLib.properConvexFunctionOn_univ_of_jensen f hf
  have hs := subdifferential_domain_spec f hp x
  have hri : x ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ f) := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior hx
  refine ⟨(hs.2.1 hri).2.1.1, ?_⟩
  have hdom : finite_domain (upperDirectionalDerivativeAt f x) = Set.univ := by
    ext y
    simp only [mem_finite_domain, mem_univ, iff_true]
    exact ⟨lt_top_iff_ne_top.mpr ((hs.2.2.2 hx y).1),
      ((hs.2.2.2 hx y).2)⟩
  rw [hdom, interior_univ]

/-- A differentiable directional derivative selects the singleton containing its gradient. -/
theorem normalFace_eq_singleton_of_differentiable
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f) {x y p : Fin n → ℝ}
    (hx : x ∈ interior (effectiveDomain Set.univ f))
    (hdiff : ERealFunction.CoordinateDifferentiableAt (upperDirectionalDerivativeAt f x) y)
    (hgrad : ERealFunction.coordinateGradientAt hdiff = p) :
    subdifferentialNormalFaceAt f x y = ({p} : Set (Fin n → ℝ)) := by
  rw [← directional_preimage_eq_normalFace f hf hx, eq_singleton_iff_unique_mem, ← hgrad]
  have hc := (directional_convex_finite f hf hx).1
  exact ⟨ERealFunction.coordinateGradient_mem_subgradientPreimage hc hdiff,
    fun _ hu ↦ ERealFunction.eq_coordinateGradient_of_mem_subgradientPreimage hc hdiff hu⟩

/-- The exposed points of the coordinate subdifferential are exactly gradients of the
directional derivative at its differentiability points. -/
theorem isExposedPoint_subgradientPreimage_iff_exists_directionalGradient
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : IsJensenProperConvex f) {x p : Fin n → ℝ}
    (hx : x ∈ interior (effectiveDomain Set.univ f)) :
    IsExposedPoint (dotProductEquiv ℝ (Fin n) ⁻¹' subgradientInequalitySet f x) p ↔
      ∃ y : Fin n → ℝ,
        ∃ hdiff : ERealFunction.CoordinateDifferentiableAt (upperDirectionalDerivativeAt f x) y,
          ERealFunction.coordinateGradientAt hdiff = p := by
  let D := upperDirectionalDerivativeAt f x
  have hp := ReasLib.properConvexFunctionOn_univ_of_jensen f hf
  have hfin : f x ≠ ⊤ ∧ f x ≠ ⊥ := ⟨mem_effectiveDomain_imp_ne_top (interior_subset hx), hf.1.1 x⟩
  have hconv := (directional_subdiff_spec f hp.1 x hfin (dotProductEquiv ℝ (Fin n) 0)).2.2.1
  obtain ⟨hDc, hDdom⟩ := directional_convex_finite f hf hx
  constructor
  · rintro ⟨_, _, l, hl⟩
    obtain ⟨y, rfl⟩ := (dotProductEquiv ℝ (Fin n)).surjective l
    have hface : subdifferentialNormalFaceAt f x y = {p} :=
      (normalFace_eq_maximizers f x y).trans hl.symm
    have hy : y ∈ interior (finite_domain D) := hDdom.symm ▸ mem_univ y
    have hy' : y ∈ effective_domain D := (interior_subset hy).1
    let e := (dotProductEquiv ℝ (Fin n)).trans LinearMap.toContinuousLinearMap
    have he (z : Fin n → ℝ) :
        e z ∈ strongDualSubdifferential D y ↔ z ∈ subdifferentialNormalFaceAt f x y := by
      rw [← directional_preimage_eq_normalFace f hf hx,
        subgradientInequalitySet_eq_subdifferential hy']
      rfl
    have hs : (strongDualSubdifferential D y).Subsingleton := by
      intro u hu v hv
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨v, rfl⟩ := e.surjective v
      exact congrArg e ((Set.mem_singleton_iff.mp (hface ▸ (he u).mp hu)).trans
        (Set.mem_singleton_iff.mp (hface ▸ (he v).mp hv)).symm)
    have hDconv : is_convex_function D :=
      (convexFunctionOn_univ_iff_is_convex_function D).mp hDc
    obtain ⟨g, _, hg⟩ :=
      exists_dualSubgradient_eq_directionalDerivative_apply_of_subsingleton D y hDconv hy hs
    have hDdiff : is_differentiable_at D y :=
      ⟨hy, (hasFDerivAt_toReal_of_directionalDerivativeEq_apply D y hDconv hy hg).differentiableAt⟩
    have hdiff : ERealFunction.CoordinateDifferentiableAt D y :=
      ERealFunction.coordinateDifferentiableAt_iff_is_differentiable_at.mpr hDdiff
    refine ⟨y, hdiff, Set.mem_singleton_iff.mp ?_⟩
    rw [← hface, ← directional_preimage_eq_normalFace f hf hx]
    exact ERealFunction.coordinateGradient_mem_subgradientPreimage hDc hdiff
  · rintro ⟨y, hdiff, hgrad⟩
    have hface := normalFace_eq_singleton_of_differentiable f hf hx hdiff hgrad
    refine ⟨hconv, ?_, dotProductEquiv ℝ (Fin n) y,
      hface.symm.trans (normalFace_eq_maximizers f x y)⟩
    rw [← hface]
    exact fun _ hz ↦ hz.1

/-- An exposed coordinate supporting slope is the unique member of a normal face. -/
lemma exists_singleton_normalFace_of_mem_exposedPoints
    {n : Nat} (f : (Fin n → Real) → EReal)
    {x p : Fin n → Real}
    (hp :
      p ∈ (((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x).exposedPoints ℝ)) :
    ∃ y : Fin n → Real, subdifferentialNormalFaceAt f x y = ({p} : Set (Fin n → Real)) := by
  let C : Set (Fin n → Real) :=
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x)
  rw [exposed_point_def] at hp
  rcases hp with ⟨hpC, l, hl⟩
  let y : Fin n → Real := (dotProductEquiv Real (Fin n)).symm l
  have hy_eq : (dotProductEquiv Real (Fin n) y : Module.Dual ℝ (Fin n → Real)) = ↑l := by
    simp [y]
  have hy_apply : ∀ z : Fin n → Real, l z = dotProduct y z := by
    intro z
    have hEval :=
      congrArg (fun φ : Module.Dual ℝ (Fin n → Real) ↦ φ z) hy_eq
    simpa [dotProductEquiv_apply_apply] using hEval.symm
  refine ⟨y, ?_⟩
  ext q
  constructor
  · intro hq
    have hqC : q ∈ C := by
      simpa [C] using hq.1
    have hpq : l p ≤ l q := by
      have hpq' : dotProduct y (p - q) ≤ 0 := hq.2 p (by simpa [C] using hpC)
      rw [dotProduct_sub] at hpq'
      rw [hy_apply, hy_apply]
      linarith
    have hqSingleton : q ∈ ({p} : Set (Fin n → Real)) := by
      exact Set.mem_singleton_iff.2 ((hl q hqC).2 hpq)
    simpa using hqSingleton
  · intro hq
    have hqEq : q = p := Set.mem_singleton_iff.1 hq
    subst q
    refine ⟨?_, ?_⟩
    · simpa [C] using hpC
    · intro z hz
      have hpMax : l z ≤ l p := (hl z (by simpa [C] using hz)).1
      rw [dotProduct_sub]
      have hzy : dotProduct y z ≤ dotProduct y p := by
        rwa [← hy_apply, ← hy_apply]
      linarith

/-- An exposed coordinate supporting slope admits an exposing direction nonpositive on the domain normals. -/
lemma exists_singleton_normalFace_nonpos_domainNormals
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hdom : (interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).Nonempty)
    {x p : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hp :
      p ∈ (((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x).exposedPoints ℝ)) :
    ∃ y : Fin n → Real,
      subdifferentialNormalFaceAt f x y = ({p} : Set (Fin n → Real)) ∧
        ∀ v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
            normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x),
          dotProduct v y ≤ 0 := by
  let C : Set (Fin n → Real) :=
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x)
  let K : Set (Fin n → Real) :=
    ((dotProductEquiv Real (Fin n)) ⁻¹'
      normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x)
  rcases
      exists_singleton_normalFace_of_mem_exposedPoints
        (f := f) (x := x) hp with
    ⟨y, hFace⟩
  refine ⟨y, hFace, ?_⟩
  have hpFace : p ∈ subdifferentialNormalFaceAt f x y := by simpa [hFace]
  have hpC : p ∈ C := by
    simpa [C] using hpFace.1
  intro v hv
  have hvRec :
      v ∈ Set.rayRecessionCone ℝ C :=
    domainNormal_mem_recessionCone_subgradientPreimage
      (f := f) hf hdom hx (by simpa [K] using hv)
  have hpvC : p + (1 : Real) • v ∈ C := hvRec hpC 1 zero_le_one
  have hineq :
      dotProduct y ((p + (1 : Real) • v) - p) ≤ 0 :=
    hpFace.2 (p + (1 : Real) • v) (by simpa [C] using hpvC)
  simpa [dotProduct_comm] using hineq

/-- An exposed coordinate supporting slope admits an exposing direction strictly negative on nonzero domain normals. -/
lemma exists_singleton_normalFace_strict_domainNormals
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hdom : (interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).Nonempty)
    {x p : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hp :
      p ∈ (((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x).exposedPoints ℝ)) :
    ∃ y : Fin n → Real,
      subdifferentialNormalFaceAt f x y = ({p} : Set (Fin n → Real)) ∧
        ∀ v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
            normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x),
          v ≠ 0 → dotProduct v y < 0 := by
  let C : Set (Fin n → Real) :=
    ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x)
  let K : Set (Fin n → Real) :=
    ((dotProductEquiv Real (Fin n)) ⁻¹'
      normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x)
  obtain ⟨y, hFace, hyPolar⟩ :=
    exists_singleton_normalFace_nonpos_domainNormals
      (f := f) hf hdom hx hp
  refine ⟨y, hFace, ?_⟩
  have hpFace : p ∈ subdifferentialNormalFaceAt f x y := by
    simpa [hFace]
  have hpC : p ∈ C := by
    simpa [C] using hpFace.1
  intro v hv hvne
  have hvle : dotProduct v y ≤ 0 := hyPolar v hv
  by_contra hnotlt
  have hnonneg : 0 ≤ dotProduct v y := le_of_not_gt hnotlt
  have hEq : dotProduct v y = 0 := by linarith
  have hvRec :
      v ∈ Set.rayRecessionCone ℝ C :=
    domainNormal_mem_recessionCone_subgradientPreimage
      (f := f) hf hdom hx (by simpa [K] using hv)
  have hpvC : p + (1 : Real) • v ∈ C := hvRec hpC 1 zero_le_one
  have hpvFace : p + (1 : Real) • v ∈ subdifferentialNormalFaceAt f x y := by
    refine ⟨by simpa [C] using hpvC, ?_⟩
    intro z hz
    have hzle : dotProduct y z ≤ dotProduct y p := by
      have hzface : dotProduct y (z - p) ≤ 0 := hpFace.2 z hz
      rw [dotProduct_sub] at hzface
      linarith
    have hpvEq : dotProduct y (p + (1 : Real) • v) = dotProduct y p := by
      have hEq' : dotProduct y v = 0 := by simpa [dotProduct_comm] using hEq
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, one_mul, hEq', add_zero]
    rw [dotProduct_sub, hpvEq]
    linarith
  have hpvEq : p + (1 : Real) • v = p := by
    simpa [hFace] using hpvFace
  have hvZero : v = 0 := by
    have hsubEq := congrArg (fun z : Fin n → Real ↦ z - p) hpvEq
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hsubEq
  exact hvne hvZero

/-- A nonempty normal face is bounded when its exposing direction pairs strictly
negatively with every nonzero coordinate normal to the effective domain. -/
theorem normalFace_isBounded_of_strict_domainNormals
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {x y p : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hpFace : p ∈ subdifferentialNormalFaceAt f x y)
    (hyStrict :
      ∀ v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
          normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x),
        v ≠ 0 → dotProduct v y < 0) :
    Bornology.IsBounded (subdifferentialNormalFaceAt f x y) := by
  let domf : Set (Fin n → Real) := effectiveDomain (Set.univ : Set (Fin n → Real)) f
  let C : Set (Fin n → Real) := ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x)
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hxFinite : f x ≠ ⊤ ∧ f x ≠ ⊥ := by
    exact
      ⟨mem_effectiveDomain_imp_ne_top
          (S := (Set.univ : Set (Fin n → Real))) (f := f) hx,
        hproper.2.2 x (by simp)⟩
  have hCclosed : IsClosed C := by
    exact
      (ERealConvex.directional_subdiff_spec
        (f := f) hfConv x hxFinite (dotProductEquiv Real (Fin n) 0)).2.1
  have hCconv : Convex Real C := by
    exact
      (ERealConvex.directional_subdiff_spec
        (f := f) hfConv x hxFinite (dotProductEquiv Real (Fin n) 0)).2.2.1
  have hFaceEq :
      subdifferentialNormalFaceAt f x y =
        C ∩ {q : Fin n → Real | dotProduct q y = dotProduct p y} := by
    ext q
    constructor
    · intro hq
      refine ⟨hq.1, ?_⟩
      have hpq : dotProduct y (p - q) ≤ 0 := hq.2 p hpFace.1
      have hqp : dotProduct y (q - p) ≤ 0 := hpFace.2 q hq.1
      have hEq : dotProduct y q = dotProduct y p := by
        have h1 : dotProduct y p ≤ dotProduct y q := by
          rw [dotProduct_sub] at hpq
          linarith
        have h2 : dotProduct y q ≤ dotProduct y p := by
          rw [dotProduct_sub] at hqp
          linarith
        exact le_antisymm h2 h1
      simpa [dotProduct_comm] using hEq
    · rintro ⟨hqC, hqEq⟩
      refine ⟨hqC, ?_⟩
      intro z hz
      have hzLe : dotProduct y z ≤ dotProduct y p := by
        have hpz : dotProduct y (z - p) ≤ 0 := hpFace.2 z hz
        rw [dotProduct_sub] at hpz
        linarith
      rw [dotProduct_sub]
      have hqEq' : dotProduct y q = dotProduct y p := by
        simpa [dotProduct_comm] using hqEq
      linarith
  have hFaceClosed : IsClosed (subdifferentialNormalFaceAt f x y) := by
    rw [hFaceEq]
    refine hCclosed.inter ?_
    have hcont : Continuous fun q : Fin n → Real ↦ dotProduct q y := by
      have heq : (fun q : Fin n → Real ↦ dotProduct q y) = (dotProductEquiv Real (Fin n) y) := by
        funext q
        simp only [dotProductEquiv_apply_apply, dotProduct_comm]
      rw [heq]
      exact (dotProductEquiv Real (Fin n) y).continuous_of_finiteDimensional
    exact isClosed_eq hcont continuous_const
  have hFaceConv : Convex Real (subdifferentialNormalFaceAt f x y) := by
    rw [hFaceEq]
    refine hCconv.inter ?_
    intro q hq r hr a b ha hb hab
    change dotProduct (a • q + b • r) y = dotProduct p y
    calc
      dotProduct (a • q + b • r) y = a * dotProduct q y + b * dotProduct r y := by
        simp [dotProduct_add, smul_dotProduct]
      _ = dotProduct p y := by
        rw [hq, hr]
        rw [← add_mul, hab, one_mul]
  have hRecZero :
      Set.rayRecessionCone ℝ (subdifferentialNormalFaceAt f x y) = ({0} : Set (Fin n → Real)) := by
    ext v
    constructor
    · intro hv
      have hpvFace : p + (1 : Real) • v ∈ subdifferentialNormalFaceAt f x y := by
        exact hv hpFace 1 (by norm_num)
      have hvyLe : dotProduct v y ≤ 0 := by
        have hpair : dotProduct y ((p + (1 : Real) • v) - p) ≤ 0 := hpFace.2 _ hpvFace.1
        simpa [dotProduct_comm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hpair
      have h0LeVY : 0 ≤ dotProduct v y := by
        have hpair : dotProduct y (p - (p + (1 : Real) • v)) ≤ 0 := hpvFace.2 p hpFace.1
        simpa [dotProduct_comm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hpair
      have hvInNormal :
          v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' normal_cone domf x) := by
        rw [Set.mem_preimage]
        refine (mem_normal_cone_iff).2 ?_
        constructor
        · simpa [domf] using hx
        · intro z hz
          have hzFinite : f z ≠ ⊤ ∧ f z ≠ ⊥ := by
            exact
              ⟨mem_effectiveDomain_imp_ne_top
                  (S := (Set.univ : Set (Fin n → Real))) (f := f) hz,
                hproper.2.2 z (by simp)⟩
          lift f x to Real using hxFinite with xr hxr
          lift f z to Real using hzFinite with zr hzr
          have hpReal : xr + dotProduct p (z - x) ≤ zr := by
            exact
              EReal.coe_le_coe_iff.mp
                (by simpa [hxr, hzr, dotProductEquiv_apply_apply, EReal.coe_add] using hpFace.1 z)
          have hvLe : dotProduct v (z - x) ≤ 0 := by
            by_contra hvPos
            have hvPos' : 0 < dotProduct v (z - x) := lt_of_not_ge hvPos
            let A : Real := max 0 (zr - xr - dotProduct p (z - x)) + 1
            let a : Real := A / dotProduct v (z - x)
            have hApos : 0 < A := by
              dsimp [A]
              positivity
            have haPos : 0 < a := by
              dsimp [a]
              positivity
            have hpavFace : p + a • v ∈ subdifferentialNormalFaceAt f x y := by
              exact hv hpFace a haPos.le
            have hpavReal :
                xr + (dotProduct p (z - x) + a * dotProduct v (z - x)) ≤ zr := by
              exact
                EReal.coe_le_coe_iff.mp
                  (by
                    simpa [hxr, hzr, dotProductEquiv_apply_apply, EReal.coe_add, dotProduct_sub,
                      add_assoc, add_left_comm, add_comm, dotProduct_add, smul_dotProduct] using
                      hpavFace.1 z)
            have haMul : a * dotProduct v (z - x) = A := by
              dsimp [a, A]
              field_simp [hvPos']
            have hgt : zr < xr + (dotProduct p (z - x) + a * dotProduct v (z - x)) := by
              rw [haMul]
              dsimp [A]
              linarith [le_max_right 0 (zr - xr - dotProduct p (z - x))]
            exact (not_lt_of_ge hpavReal) hgt
          simpa [dotProductEquiv_apply_apply] using hvLe
      by_cases hv0 : v = 0
      · simpa [hv0]
      · have hstrict : dotProduct v y < 0 := hyStrict v hvInNormal hv0
        linarith
    · intro hv
      have hv0 : v = 0 := by simpa using hv
      subst hv0
      show (0 : Fin n → Real) ∈ Set.rayRecessionCone ℝ (subdifferentialNormalFaceAt f x y)
      intro q hq a ha
      simpa using hq
  exact
    (Set.isBounded_iff_rayRecessionCone_eq_singleton_zero ⟨p, hpFace⟩ hFaceClosed hFaceConv).2 hRecZero

end ERealConvex
