/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.FunctionOn
public import ReasLib.Analysis.Convex.Conjugate.Affine
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
public import ReasLib.Analysis.Convex.Sublevel
public import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Eqns

/-!
# Approximate subgradients of convex functions

An `ε`-subgradient at a finite point of a convex function gives a global
affine minorant whose value at that point is lower by `ε`. In real
coordinates the approximate subdifferential is a sublevel set of the
Fenchel conjugate of the translated and normalized function. These sets
are closed and convex, grow with `ε`, and intersect over all positive
`ε` to give the ordinary subdifferential. Their support function is the
supremum of the directional pairings with the approximate subgradients.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

@[expose] public section

/-- A dual vector `xStar` is an `ε`-subgradient of `f` at `x` when `f` is convex, `f` is finite
at `x`, and `xStar` satisfies the approximate subgradient inequality
`f z ≥ (f x - ε) + ⟪xStar, z - x⟫` for every `z`, with `ε ≥ 0`. -/
def IsApproximateSubgradientAt {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) (ε : NNReal)
    (xStar : Module.Dual ℝ (Fin n → ℝ)) : Prop :=
  ConvexFunction f ∧
    (f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) ∧
    ∀ z, f z ≥ (f x - ((ε : ℝ) : EReal)) + ((xStar (z - x) : ℝ) : EReal)

/-- For a convex function `f` finite at `x`, the
approximate subdifferential `∂_ε f(x)` is the set of all dual vectors `xStar` such that
`ε ≥ 0`, `f` is convex, `f x` is finite, and `f z ≥ (f x - ε) + ⟪xStar, z - x⟫` for every `z`;
equivalently, its elements are the `ε`-subgradients of `f` at `x`. -/
def approximateSubdifferentialAt {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) (ε : NNReal) :
    Set (Module.Dual ℝ (Fin n → ℝ)) :=
  {xStar | IsApproximateSubgradientAt f x ε xStar}

/-- Scoped notation for the pointwise approximate subdifferential. With
`open scoped ConvexAnalysis`, write `∂[ε] f x` or `∂[ε] f (x)` for
`approximateSubdifferentialAt f x ε`. -/
scoped[ConvexAnalysis] notation "∂[" ε "] " f:max x:max =>
  approximateSubdifferentialAt f x ε

open scoped ConvexAnalysis

/-- An element of the approximate subdifferential is exactly an approximate supporting slope. -/
@[simp] theorem mem_approximateSubdifferentialAt_iff {n : ℕ}
    {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {ε : NNReal}
    {xStar : Module.Dual ℝ (Fin n → ℝ)} :
    xStar ∈ ∂[ε] f x ↔ IsApproximateSubgradientAt f x ε xStar :=
  Iff.rfl

/-- Vector membership in the approximate subdifferential is the
translated affine-minorant inequality. -/
lemma mem_approximateSubdifferential_iff_affine_minorant
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) (ε : NNReal) (xStar : Fin n → ℝ) :
    dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x ε ↔
      ∀ y : Fin n → ℝ,
        (((dotProduct y xStar - ε : ℝ) : EReal) ≤ translatedDifferenceFunctionAt f x y) := by
  constructor
  · intro hxApprox
    change IsApproximateSubgradientAt f x ε (dotProductEquiv ℝ (Fin n) xStar) at hxApprox
    intro y
    have hy := hxApprox.2.2 (x + y)
    have hy' : (((dotProduct y xStar - ε : ℝ) : EReal) + f x) ≤ f (x + y) := by
      -- Evaluate the approximate-subgradient inequality at `z = x + y` and simplify the increment.
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, dotProduct_comm] using hy
    exact
      (EReal.le_sub_iff_add_le (a := ((dotProduct y xStar - ε : ℝ) : EReal))
        (b := f x) (c := f (x + y)) (Or.inl hx.2) (Or.inl hx.1)).2 hy'
  · intro hminorant
    change IsApproximateSubgradientAt f x ε (dotProductEquiv ℝ (Fin n) xStar)
    refine ⟨hf, hx, ?_⟩
    intro z
    have hz :=
      hminorant (z - x)
    have hz' : (((dotProduct (z - x) xStar - ε : ℝ) : EReal) + f x) ≤ f z :=
      (EReal.le_sub_iff_add_le (a := ((dotProduct (z - x) xStar - ε : ℝ) : EReal))
        (b := f x) (c := f z) (Or.inl hx.2) (Or.inl hx.1)).1 (by simpa [translatedDifferenceFunctionAt] using hz)
    -- Reassemble the textbook inequality from the translated one.
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, dotProduct_comm] using hz'

/-- The translated conjugate sublevel condition is equivalent to
approximate-subgradient membership. -/
lemma mem_approximateSubdifferential_iff_conjugate_le
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) (ε : NNReal) (xStar : Fin n → ℝ) :
    dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x ε ↔
      ERealConvex.fenchelConjugate (translatedDifferenceFunctionAt f x) xStar ≤ ((ε : ℝ) : EReal) := by
  -- Apply the standard conjugate-vs-affine-minorant characterization to the translated function.
  rw [fenchelConjugate_le_coe_iff_affine_le (n := n) (f := translatedDifferenceFunctionAt f x)
    (b := xStar) (μ := ε)]
  exact
    mem_approximateSubdifferential_iff_affine_minorant
      (f := f) hf x hx ε xStar

/-- After identifying vectors with dual vectors, the
approximate subdifferential is exactly the corresponding translated-conjugate sublevel set. -/
private lemma approximateSubdifferential_preimage_eq_conjugateSublevel
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) (ε : NNReal) :
    ((dotProductEquiv ℝ (Fin n)) ⁻¹' approximateSubdifferentialAt f x ε) =
      (ERealConvex.fenchelConjugate (translatedDifferenceFunctionAt f x)) ⁻¹' Set.Iic (((ε : ℝ) : EReal)) := by
  ext xStar
  -- Membership on either side is the same translated-conjugate inequality.
  simp [Set.mem_preimage, Set.mem_Iic,
    mem_approximateSubdifferential_iff_conjugate_le
      (f := f) hf x hx ε xStar]

/-- The conjugate of the translated difference at a finite base value is nonnegative. -/
private lemma translatedDifferenceConjugate_nonneg
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) (xStar : Fin n → ℝ) :
    0 ≤ ERealConvex.fenchelConjugate (translatedDifferenceFunctionAt f x) xStar := by
  have hzero : translatedDifferenceFunctionAt f x 0 = 0 := by
    -- The translated difference vanishes at the origin because `f x` is finite.
    simp [translatedDifferenceFunctionAt, EReal.sub_self hx.1 hx.2]
  exact fenchelConjugate_nonneg_of_nonneg_zero _ hzero xStar

/-- For a convex function finite at the base point, a coordinate slope at zero tolerance
satisfies the exact supporting inequality. -/
lemma mem_approximateSubdifferential_zero_iff
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) (xStar : Fin n → ℝ) :
    dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x 0 ↔
      dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x := by
  constructor
  · intro hxApprox
    change IsApproximateSubgradientAt f x 0 (dotProductEquiv ℝ (Fin n) xStar) at hxApprox
    change SatisfiesSubgradientInequality f x (dotProductEquiv ℝ (Fin n) xStar)
    -- Setting `ε = 0` collapses the approximate inequality to the exact subgradient inequality.
    simpa [IsApproximateSubgradientAt, SatisfiesSubgradientInequality] using hxApprox.2.2
  · intro hxSub
    change IsApproximateSubgradientAt f x 0 (dotProductEquiv ℝ (Fin n) xStar)
    refine ⟨hf, hx, ?_⟩
    -- Conversely, an exact subgradient is automatically a `0`-subgradient.
    simpa [SatisfiesSubgradientInequality] using mem_subgradientInequalitySet.mp hxSub

/-- A nonnegative extended real that is bounded by every positive
real must already be at most zero. -/
private lemma le_zero_of_le_all_positive_tolerances
    {a : EReal}
    (ha_nonneg : 0 ≤ a)
    (ha_le : ∀ ε : {ε : NNReal // 0 < ε}, a ≤ ((ε.1 : ℝ) : EReal)) :
    a ≤ 0 := by
  by_contra hnot
  have hne : a ≠ 0 := by
    intro ha0
    exact hnot (ha0.le)
  have hlt : (0 : EReal) < a := lt_of_le_of_ne ha_nonneg hne.symm
  obtain ⟨r, hr0, hra⟩ := EReal.exists_between_coe_real hlt
  have hr_pos : 0 < r := by
    exact (EReal.coe_lt_coe_iff).1 hr0
  let ε : {ε : NNReal // 0 < ε} := ⟨⟨r, le_of_lt hr_pos⟩, by exact hr_pos⟩
  have hle_r : a ≤ ((r : ℝ) : EReal) := by
    exact ha_le ε
  exact (not_le_of_gt hra) hle_r

/-- Let `f` be convex and finite at `x`, and define
`h(y) = f (x + y) - f x`. Then `h^*(xStar) = f^*(xStar) + f x - ⟪x, xStar⟫`.
Under the Euclidean identification of vectors with dual vectors, one has
`xStar ∈ ∂_ε f(x)` if and only if `h^*(xStar) ≤ ε`. In particular,
`∂_ε f(x)` is a closed convex set, it decreases as `ε` decreases, and
`⋂_{ε > 0} ∂_ε f(x) = ∂f(x)`. -/
theorem approximateSubdifferential_conjugate_le_and_properties
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    (∀ xStar : Fin n → ℝ,
      ERealConvex.fenchelConjugate (translatedDifferenceFunctionAt f x) xStar =
        ERealConvex.fenchelConjugate f xStar + f x - ((dotProduct x xStar : ℝ) : EReal)) ∧
    (∀ (ε : NNReal) (xStar : Fin n → ℝ),
      dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x ε ↔
        ERealConvex.fenchelConjugate (translatedDifferenceFunctionAt f x) xStar ≤ ((ε : ℝ) : EReal)) ∧
    (∀ ε : NNReal,
      IsClosed ((dotProductEquiv ℝ (Fin n)) ⁻¹' approximateSubdifferentialAt f x ε)) ∧
    (∀ ε : NNReal,
      Convex ℝ ((dotProductEquiv ℝ (Fin n)) ⁻¹' approximateSubdifferentialAt f x ε)) ∧
    (∀ eps1 eps2 : NNReal,
      eps1 ≤ eps2 → approximateSubdifferentialAt f x eps1 ⊆ approximateSubdifferentialAt f x eps2) ∧
    (⋂ ε : {ε : NNReal // 0 < ε}, approximateSubdifferentialAt f x ε.1) = subgradientInequalitySet f x := by
  let h : (Fin n → ℝ) → EReal := translatedDifferenceFunctionAt f x
  have hclosedConvex : LowerSemicontinuous (ERealConvex.fenchelConjugate h) ∧ ConvexFunction (ERealConvex.fenchelConjugate h) :=
    fenchelConjugate_closedConvex (n := n) (f := h)
  have hpreimage_eq :
      ∀ ε : NNReal,
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' approximateSubdifferentialAt f x ε) =
          (ERealConvex.fenchelConjugate h) ⁻¹' Set.Iic (((ε : ℝ) : EReal)) := by
    intro ε
    simpa [h] using
      approximateSubdifferential_preimage_eq_conjugateSublevel
        (f := f) hf x hx ε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro xStar
    -- First compute the translated Fenchel conjugate explicitly.
    simpa [h] using
      ERealConvex.fenchelConjugate_translatedDifference
        (f := f) x hx xStar
  · intro ε xStar
    -- Then read approximate subgradients as conjugate sublevel points.
    simpa [h] using
      mem_approximateSubdifferential_iff_conjugate_le
        (f := f) hf x hx ε xStar
  · intro ε
    -- Closedness follows because Fenchel conjugates are lower semicontinuous.
    rw [hpreimage_eq ε]
    exact
      (lowerSemicontinuous_iff_isClosed_preimage (f := ERealConvex.fenchelConjugate h)).1
        hclosedConvex.1 (((ε : ℝ) : EReal))
  · intro ε
    -- Convexity follows from convexity of Fenchel conjugates and convexity of sublevel sets.
    rw [hpreimage_eq ε]
    simpa [Set.preimage, Set.Iic] using
      (convexFunction_level_sets_convex (f := ERealConvex.fenchelConjugate h) hclosedConvex.2
        (α := (((ε : ℝ) : EReal)))).2
  · intro eps1 eps2 hε xDual hxDual
    let xStar : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm xDual
    have hxDual' : dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x eps1 := by
      simpa [xStar] using hxDual
    have hle1 :
        ERealConvex.fenchelConjugate h xStar ≤ ((eps1 : ℝ) : EReal) :=
      (mem_approximateSubdifferential_iff_conjugate_le
        (f := f) hf x hx eps1 xStar).1 hxDual'
    have hle2 :
        ERealConvex.fenchelConjugate h xStar ≤ ((eps2 : ℝ) : EReal) :=
      le_trans hle1 (by exact_mod_cast hε)
    have hxDual'' : dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x eps2 :=
      (mem_approximateSubdifferential_iff_conjugate_le
        (f := f) hf x hx eps2 xStar).2 hle2
    -- Increasing `ε` enlarges the corresponding conjugate sublevel set.
    simpa [xStar] using hxDual''
  · ext xDual
    let xStar : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm xDual
    constructor
    · intro hxInter
      have hle_all :
          ∀ ε : {ε : NNReal // 0 < ε},
            ERealConvex.fenchelConjugate h xStar ≤ ((ε.1 : ℝ) : EReal) := by
        intro ε
        have hxApprox : xDual ∈ approximateSubdifferentialAt f x ε.1 :=
          Set.mem_iInter.mp hxInter ε
        have hxApprox' : dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x ε.1 := by
          simpa [xStar] using hxApprox
        exact
          (mem_approximateSubdifferential_iff_conjugate_le
            (f := f) hf x hx ε.1 xStar).1 hxApprox'
      have hnonneg :
          0 ≤ ERealConvex.fenchelConjugate h xStar := by
        simpa [h] using
          translatedDifferenceConjugate_nonneg
            (f := f) x hx xStar
      have hle0 :
          ERealConvex.fenchelConjugate h xStar ≤ (0 : EReal) :=
        le_zero_of_le_all_positive_tolerances hnonneg hle_all
      have hxApprox0 : dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x 0 :=
        (mem_approximateSubdifferential_iff_conjugate_le
          (f := f) hf x hx 0 xStar).2 hle0
      have hxSub : dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x :=
        (mem_approximateSubdifferential_zero_iff
          (f := f) hf x hx xStar).1 hxApprox0
      -- Being in every positive-`ε` set forces the `ε = 0` condition, hence true subgradient
      -- membership.
      simpa [xStar] using hxSub
    · intro hxSub
      have hxSub' : dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x := by
        simpa [xStar] using hxSub
      have hxApprox0 : dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x 0 :=
        (mem_approximateSubdifferential_zero_iff
          (f := f) hf x hx xStar).2 hxSub'
      have hle0 :
          ERealConvex.fenchelConjugate h xStar ≤ (0 : EReal) :=
        (mem_approximateSubdifferential_iff_conjugate_le
          (f := f) hf x hx 0 xStar).1 hxApprox0
      refine Set.mem_iInter.2 ?_
      intro ε
      have hleε : ERealConvex.fenchelConjugate h xStar ≤ ((ε.1 : ℝ) : EReal) :=
        le_trans hle0 (by
          have : (0 : ℝ) ≤ ε.1 := ε.1.2
          exact_mod_cast this)
      have hxApproxε : dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x ε.1 :=
        (mem_approximateSubdifferential_iff_conjugate_le
          (f := f) hf x hx ε.1 xStar).2 hleε
      -- A true subgradient lies in every positive approximate subdifferential.
      simpa [xStar] using hxApproxε

/-- The support function of the approximate subdifferential `∂_ε f(x)` evaluated on the
direction `y`, using the Euclidean identification of `ℝⁿ` with its dual. -/
noncomputable def approximateSubdifferentialSupportAt {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) (ε : NNReal) (y : Fin n → ℝ) : EReal :=
  SupportFunction.coordinate
    ((dotProductEquiv ℝ (Fin n)) ⁻¹' approximateSubdifferentialAt f x ε) y

/-- The support of approximate slopes is the coordinate support of their preimage
under the dot-product identification. -/
theorem approximateSubdifferentialSupportAt_eq_coordinate {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) (ε : NNReal) (y : Fin n → ℝ) :
    approximateSubdifferentialSupportAt f x ε y =
      SupportFunction.coordinate
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' approximateSubdifferentialAt f x ε) y :=
  rfl

/-- Approximate subdifferential support is the supremum of the dot products of the
coordinate slopes with the direction. -/
theorem approximateSubdifferentialSupportAt_eq_sSup {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x : Fin n → ℝ) (ε : NNReal) (y : Fin n → ℝ) :
    approximateSubdifferentialSupportAt f x ε y =
      sSup {z : EReal | ∃ v ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' approximateSubdifferentialAt f x ε,
        z = ((dotProduct v y : ℝ) : EReal)} := by
  rw [approximateSubdifferentialSupportAt_eq_coordinate, SupportFunction.coordinate_apply]
  congr 1
  ext z
  exact ⟨fun ⟨v, hv, he⟩ => ⟨v, hv, he.symm⟩,
    fun ⟨v, hv, he⟩ => ⟨v, hv, he.symm⟩⟩

attribute [eqns approximateSubdifferentialSupportAt_eq_sSup] approximateSubdifferentialSupportAt
