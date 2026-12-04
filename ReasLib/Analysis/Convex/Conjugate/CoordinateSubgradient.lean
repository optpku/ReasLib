/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Envelope
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
import ReasLib.Analysis.Convex.Conjugate.FenchelYoung
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Analysis.Convex.Subdifferential.Approximate
import Mathlib.Tactic.TFAE

/-! Fenchel–Young characterizations of coordinate subgradients. -/

@[expose] public section

open scoped Topology Matrix

/-- The affine-minus-function objective attains its maximum at a point exactly when
the sum of the function and its conjugate is bounded by the pairing there. -/
theorem isMaxOn_pairing_sub_iff_add_conjugate_le
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (x : E) (y : Module.Dual ℝ E) :
    IsMaxOn (fun z ↦ (y z : EReal) - f z) Set.univ x ↔
      f x + conjugate_function f y ≤ (y x : EReal) := by
  have hx : (y x : EReal) - f x ≤ conjugate_function f y := by
    rw [conjugate_function_apply]
    exact le_sSup (Set.mem_range_self x)
  rw [← conjugate_function_eq_iff_isMaxOn_pairing_sub_function, eq_comm]
  constructor
  · intro h
    have hle : conjugate_function f y ≤ (y x : EReal) - f x := le_of_eq h.symm
    have h' := (EReal.le_sub_iff_add_le (a := conjugate_function f y) (b := f x)
      (c := (y x : EReal)) (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).1 hle
    simpa only [add_comm] using h'
  · intro h
    have hle := (EReal.le_sub_iff_add_le (a := conjugate_function f y) (b := f x)
      (c := (y x : EReal)) (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))).2
        (by simpa only [add_comm] using h)
    exact le_antisymm hx hle

private theorem coordinate_fenchel_inequality {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) (x p : Fin n → ℝ) :
    ((dotProduct x p : ℝ) : EReal) ≤ f x + ERealConvex.fenchelConjugate f p := by
  obtain ⟨z, r, hr⟩ := properConvexFunctionOn_exists_finite_point hf
  have hp : IsProperExtendedRealFunction f :=
    (isProperExtendedRealFunction_iff_exists_real f).2 ⟨fun y ↦ hf.2.2 y (by simp), z, r, hr⟩
  rw [ERealConvex.fenchelConjugate_eq_conjugate_function]
  simpa only [dotProductEquiv_apply_apply, dotProduct_comm] using
    fenchel_inequality f x (dotProductEquiv ℝ (Fin n) p) hp

/-- Membership of `xStar` in the Euclidean subdifferential of `f` at `x`, via the dot-product
identification of `ℝⁿ` with its dual. -/
def IsEuclideanSubgradientAt {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x xStar : Fin n → ℝ) : Prop :=
  dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x

/-- The primal Fenchel expression `z ↦ ⟪z, xStar⟫ - f z` attains its supremum at `z = x`. -/
def PrimalFenchelSupremumAttainedAt {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x xStar : Fin n → ℝ) : Prop :=
  ∀ z : Fin n → ℝ,
    ((dotProduct z xStar : ℝ) : EReal) - f z ≤
      ((dotProduct x xStar : ℝ) : EReal) - f x

/-- The dual Fenchel expression `zStar ↦ ⟪x, zStar⟫ - f^*(zStar)` attains its supremum at
`zStar = xStar`. -/
def DualFenchelSupremumAttainedAt {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x xStar : Fin n → ℝ) : Prop :=
  ∀ zStar : Fin n → ℝ,
    ((dotProduct x zStar : ℝ) : EReal) - ERealConvex.fenchelConjugate f zStar ≤
      ((dotProduct x xStar : ℝ) : EReal) - ERealConvex.fenchelConjugate f xStar

/-- The Fenchel-Young inequality at `(x, xStar)` written as a weak inequality. -/
def FenchelYoungInequalityAt {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x xStar : Fin n → ℝ) : Prop :=
  f x + ERealConvex.fenchelConjugate f xStar ≤ ((dotProduct x xStar : ℝ) : EReal)

/-- The Fenchel-Young equality at `(x, xStar)`. -/
def FenchelYoungEqualityAt {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x xStar : Fin n → ℝ) : Prop :=
  f x + ERealConvex.fenchelConjugate f xStar = ((dotProduct x xStar : ℝ) : EReal)

/-- A Euclidean subgradient at `x` forces `f x` to be finite. -/
lemma helperForTheorem_23_5_finiteAt_of_euclideanSubgradient {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x xStar : Fin n → ℝ) (ha : IsEuclideanSubgradientAt f x xStar) :
    f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal) := by
  -- A proper convex function never takes the value `⊥`, so only `⊤` must be excluded.
  refine ⟨?_, hf.2.2 x (by simp)⟩
  obtain ⟨z0, r0, hz0⟩ := properConvexFunctionOn_exists_finite_point (n := n) (f := f) hf
  intro htop
  -- Evaluate the subgradient inequality at a finite witness to rule out `f x = ⊤`.
  change SatisfiesSubgradientInequality f x (dotProductEquiv ℝ (Fin n) xStar) at ha
  have hineq := ha z0
  rw [htop, hz0] at hineq
  have htop_le : (⊤ : EReal) ≤ (r0 : EReal) := by
    have haux :
        (⊤ : EReal) + (((dotProductEquiv ℝ (Fin n) xStar) (z0 - x) : ℝ) : EReal) =
          (⊤ : EReal) :=
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    exact haux ▸ hineq
  simp at htop_le

/-- Helper for Theorem 23.5: Fenchel-Young inequality at `x` also forces `f x` to be finite. -/
lemma helperForTheorem_23_5_finiteAt_of_fenchelYoungInequality {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x xStar : Fin n → ℝ) (hc : FenchelYoungInequalityAt f x xStar) :
    f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal) := by
  -- Properness again removes the `⊥` case, so the work is to exclude `⊤`.
  refine ⟨?_, hf.2.2 x (by simp)⟩
  obtain ⟨x0, r0, hx0⟩ := properConvexFunctionOn_exists_finite_point (n := n) (f := f) hf
  have hExists : ∃ z : Fin n → ℝ, f z ≠ (⊤ : EReal) := by
    refine ⟨x0, ?_⟩
    rw [hx0]
    simp
  have hfc_ne_bot : ERealConvex.fenchelConjugate f xStar ≠ (⊥ : EReal) :=
    fenchelConjugate_ne_bot_of_exists_ne_top (n := n) (f := f) hExists xStar
  intro htop
  -- If `f x = ⊤`, the left side of Fenchel-Young is `⊤`, contradicting the finite right side.
  have hxy : f x + ERealConvex.fenchelConjugate f xStar ≤ ((dotProduct x xStar : ℝ) : EReal) := by
    simpa [FenchelYoungInequalityAt] using hc
  rw [htop, EReal.top_add_of_ne_bot hfc_ne_bot] at hxy
  simp at hxy

/-- Subgradient membership is equivalent to the Fenchel-Young inequality
at the same point. -/
private lemma subgradient_iff_fenchelYoung {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x xStar : Fin n → ℝ) :
    IsEuclideanSubgradientAt f x xStar ↔ FenchelYoungInequalityAt f x xStar := by
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hf.1
  constructor
  · intro ha
    have hx := helperForTheorem_23_5_finiteAt_of_euclideanSubgradient f hf x xStar ha
    -- The translated-difference conjugate characterization converts exact subgradients into a
    -- `≤ 0` statement, which is exactly Fenchel-Young.
    rcases
        approximateSubdifferential_conjugate_le_and_properties
          (f := f) hfConv x hx with
      ⟨htrans, happ, _, _, _, _⟩
    have htrans' : ERealConvex.fenchelConjugate (translatedDifferenceFunctionAt f x) xStar =
        ERealConvex.fenchelConjugate f xStar + f x - ((dotProduct x xStar : ℝ) : EReal) :=
      htrans xStar
    have hApprox : dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x 0 := by
      have hSub : SatisfiesSubgradientInequality f x (dotProductEquiv ℝ (Fin n) xStar) := by
        exact ha
      change IsApproximateSubgradientAt f x 0 (dotProductEquiv ℝ (Fin n) xStar)
      refine ⟨hfConv, hx, ?_⟩
      simpa [SatisfiesSubgradientInequality] using hSub
    have hle0 : ERealConvex.fenchelConjugate (translatedDifferenceFunctionAt f x) xStar ≤ (0 : EReal) :=
      (happ 0 xStar).1 hApprox
    rw [htrans'] at hle0
    have hle : ERealConvex.fenchelConjugate f xStar + f x ≤ ((dotProduct x xStar : ℝ) : EReal) :=
      (EReal.sub_nonpos).1 hle0
    simpa [FenchelYoungInequalityAt, add_comm, add_left_comm, add_assoc] using hle
  · intro hc
    have hx := helperForTheorem_23_5_finiteAt_of_fenchelYoungInequality f hf x xStar hc
    -- Run the same translated-difference characterization in reverse.
    rcases
        approximateSubdifferential_conjugate_le_and_properties
          (f := f) hfConv x hx with
      ⟨htrans, happ, _, _, _, _⟩
    have htrans' : ERealConvex.fenchelConjugate (translatedDifferenceFunctionAt f x) xStar =
        ERealConvex.fenchelConjugate f xStar + f x - ((dotProduct x xStar : ℝ) : EReal) :=
      htrans xStar
    have hxy : ERealConvex.fenchelConjugate f xStar + f x ≤ ((dotProduct x xStar : ℝ) : EReal) := by
      simpa [FenchelYoungInequalityAt, add_comm, add_left_comm, add_assoc] using hc
    have hle0 : ERealConvex.fenchelConjugate (translatedDifferenceFunctionAt f x) xStar ≤ (0 : EReal) := by
      rw [htrans']
      exact (EReal.sub_nonpos).2 hxy
    have hApprox : dotProductEquiv ℝ (Fin n) xStar ∈ approximateSubdifferentialAt f x 0 :=
      (happ 0 xStar).2 hle0
    have hApprox' : IsApproximateSubgradientAt f x 0 (dotProductEquiv ℝ (Fin n) xStar) := by
      simpa using hApprox
    change SatisfiesSubgradientInequality f x (dotProductEquiv ℝ (Fin n) xStar)
    simpa [IsApproximateSubgradientAt, SatisfiesSubgradientInequality] using hApprox'.2.2

/-- Primal supremum attainment is equivalent to the Fenchel-Young weak
inequality. -/
theorem ERealConvex.primalAttainment_iff_fenchelYoung {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x xStar : Fin n → ℝ) :
    PrimalFenchelSupremumAttainedAt f x xStar ↔ FenchelYoungInequalityAt f x xStar := by
  simpa only [PrimalFenchelSupremumAttainedAt, FenchelYoungInequalityAt, isMaxOn_univ_iff,
    ERealConvex.fenchelConjugate_eq_conjugate_function, dotProductEquiv_apply_apply, dotProduct_comm]
    using isMaxOn_pairing_sub_iff_add_conjugate_le f x (dotProductEquiv ℝ (Fin n) xStar)

/-- The four basic conditions are equivalent. -/
theorem helperForTheorem_23_5_fourWayTFAE {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x xStar : Fin n → ℝ) :
    List.TFAE
      [ IsEuclideanSubgradientAt f x xStar
      , PrimalFenchelSupremumAttainedAt f x xStar
      , FenchelYoungInequalityAt f x xStar
      , FenchelYoungEqualityAt f x xStar
      ] := by
  -- The proof is organized around the weak Fenchel-Young inequality as the central condition.
  tfae_have 1 ↔ 3 :=
    subgradient_iff_fenchelYoung f hf x xStar
  tfae_have 2 ↔ 3 :=
    ERealConvex.primalAttainment_iff_fenchelYoung f x xStar
  tfae_have 3 ↔ 4 := by
    constructor
    · intro hc
      -- Fenchel's general inequality upgrades the weak inequality to equality.
      have hfy : ((dotProduct x xStar : ℝ) : EReal) ≤ f x + ERealConvex.fenchelConjugate f xStar :=
        coordinate_fenchel_inequality f hf x xStar
      exact le_antisymm hc hfy
    · intro hd
      exact le_of_eq hd
  tfae_finish

/-- Primal attainment for `f*` is the same statement as dual attainment
for `f`. -/
theorem ERealConvex.primalAttainment_conjugate_iff
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (x xStar : Fin n → ℝ) :
    PrimalFenchelSupremumAttainedAt (ERealConvex.fenchelConjugate f) xStar x ↔
      DualFenchelSupremumAttainedAt f x xStar := by
  -- This is only a reindexing of the variables together with symmetry of the dot product.
  constructor <;> intro h zStar <;>
    simpa [PrimalFenchelSupremumAttainedAt, DualFenchelSupremumAttainedAt, dotProduct_comm] using
      h zStar

/-- Under `(cl f)(x) = f(x)`, Fenchel-Young equality for `f*` is the
same as for `f`. -/
private lemma conjugate_equality_iff {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hfConv : ConvexFunction f)
    (x xStar : Fin n → ℝ) (hclx : convexFunctionClosure f x = f x) :
    FenchelYoungEqualityAt (ERealConvex.fenchelConjugate f) xStar x ↔ FenchelYoungEqualityAt f x xStar := by
  -- Replace the biconjugate by the closure, then use the hypothesis that the closure agrees at
  -- the base point.
  constructor <;> intro h
  · rw [FenchelYoungEqualityAt] at h ⊢
    rw [ERealConvex.biconjugate_eq_convexFunctionClosure (f := f) hfConv,
      hclx, dotProduct_comm] at h
    simpa [add_comm, add_left_comm, add_assoc] using h
  · rw [FenchelYoungEqualityAt] at h ⊢
    rw [ERealConvex.biconjugate_eq_convexFunctionClosure (f := f) hfConv,
      hclx, dotProduct_comm]
    simpa [add_comm, add_left_comm, add_assoc] using h

/-- Under `(cl f)(x) = f(x)`, Fenchel-Young equality for `cl f` is the
same as for `f`. -/
private lemma closure_equality_iff {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x xStar : Fin n → ℝ)
    (hclx : convexFunctionClosure f x = f x) :
    FenchelYoungEqualityAt (convexFunctionClosure f) x xStar ↔ FenchelYoungEqualityAt f x xStar := by
  -- The closure and the original function have the same conjugate, so only the value at `x`
  -- needs to be transported.
  have hconj : ERealConvex.fenchelConjugate (convexFunctionClosure f) = ERealConvex.fenchelConjugate f :=
    fenchelConjugate_eq_of_convexFunctionClosure n f
  have heval : ERealConvex.fenchelConjugate (convexFunctionClosure f) xStar = ERealConvex.fenchelConjugate f xStar := congrFun hconj xStar
  unfold FenchelYoungEqualityAt
  rw [heval, hclx]

/-- A coordinate subgradient is equivalent to primal attainment and Fenchel–Young equality.
When the convex closure agrees at the base point, conjugate subgradients, dual attainment,
and subgradients of the closure satisfy the same equivalence. -/
theorem euclidean_subgradient_iff_fenchel_supremum_attainment_and_fenchelYoung
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x xStar : Fin n → ℝ) :
    List.TFAE
      [ IsEuclideanSubgradientAt f x xStar
      , PrimalFenchelSupremumAttainedAt f x xStar
      , FenchelYoungInequalityAt f x xStar
      , FenchelYoungEqualityAt f x xStar
      ] ∧
    (convexFunctionClosure f x = f x →
      List.TFAE
        [ IsEuclideanSubgradientAt f x xStar
        , PrimalFenchelSupremumAttainedAt f x xStar
        , FenchelYoungInequalityAt f x xStar
        , FenchelYoungEqualityAt f x xStar
        , IsEuclideanSubgradientAt (ERealConvex.fenchelConjugate f) xStar x
        , DualFenchelSupremumAttainedAt f x xStar
        , IsEuclideanSubgradientAt (convexFunctionClosure f) x xStar
        ]) := by
  have hFour := helperForTheorem_23_5_fourWayTFAE f hf x xStar
  refine ⟨hFour, ?_⟩
  intro hclx
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hf.1
  have hFourConjugate :=
    helperForTheorem_23_5_fourWayTFAE (ERealConvex.fenchelConjugate f)
      (proper_fenchelConjugate_of_proper (n := n) (f := f) hf) xStar x
  have hClosureProper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (convexFunctionClosure f) :=
    (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := f) hf).1.2
  have hFourClosure :=
    helperForTheorem_23_5_fourWayTFAE (convexFunctionClosure f) hClosureProper x xStar
  -- Each extra clause is transported back to the original Fenchel-Young equality.
  tfae_have 1 ↔ 4 := by
    simpa using hFour.out 0 3
  tfae_have 2 ↔ 4 := by
    simpa using hFour.out 1 3
  tfae_have 3 ↔ 4 := by
    simpa using hFour.out 2 3
  tfae_have 5 ↔ 4 := by
    exact (hFourConjugate.out 0 3).trans
      (conjugate_equality_iff f hfConv x xStar hclx)
  tfae_have 6 ↔ 4 := by
    exact
      (ERealConvex.primalAttainment_conjugate_iff
        f x xStar).symm.trans <|
      (hFourConjugate.out 1 3).trans
        (conjugate_equality_iff
          f hfConv x xStar hclx)
  tfae_have 7 ↔ 4 := by
    exact (hFourClosure.out 0 3).trans
      (closure_equality_iff f x xStar hclx)
  tfae_finish

/-- A closed proper convex function agrees pointwise with its
closure. -/
private lemma closure_eq_at_of_closed
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x : Fin n → ℝ) :
    convexFunctionClosure f x = f x := by
  -- Properness excludes the value `⊥`, which is the missing hypothesis for the closure theorem.
  have hnotbot : ∀ y : Fin n → ℝ, f y ≠ (⊥ : EReal) := by
    intro y
    have hy : y ∈ (Set.univ : Set (Fin n → ℝ)) := by
      simp
    exact hproper.2.2 y hy
  -- Specializing the function equality at `x` gives the pointwise identity needed later.
  exact congrArg (fun g : (Fin n → ℝ) → EReal ↦ g x)
    (convexFunctionClosure_eq_of_closedConvexFunction (f := f) hclosed hnotbot)

/-- Helper for Corollary 23.5.1: Theorem 23.5 identifies the original and conjugate Euclidean
subgradient conditions once closure agrees with the function at the base point. -/
private lemma conjugate_subgradient_iff
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x xStar : Fin n → ℝ) :
    IsEuclideanSubgradientAt (ERealConvex.fenchelConjugate f) xStar x ↔
      IsEuclideanSubgradientAt f x xStar := by
  -- Use the seven-way equivalence at the point of closure agreement.
  have hTFAE :=
    (euclidean_subgradient_iff_fenchel_supremum_attainment_and_fenchelYoung
      f hproper x xStar).2
      (closure_eq_at_of_closed f hclosed hproper x)
  -- In that list, condition 5 is the conjugate subgradient statement and condition 1 is the
  -- original subgradient statement.
  simpa using hTFAE.out 4 0

/-- The subgradient relation of a closed proper convex function is inverted by conjugation. -/
theorem euclidean_subgradient_fenchelConjugate_iff
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x xStar : Fin n → ℝ) :
    IsEuclideanSubgradientAt (ERealConvex.fenchelConjugate f) xStar x ↔
      IsEuclideanSubgradientAt f x xStar := by
  -- This corollary is exactly the `5 ↔ 1` slice of Theorem 23.5 after identifying `cl f` with `f`.
  exact conjugate_subgradient_iff f hclosed hproper x xStar

/-- One Euclidean subgradient witness already forces the closure to
agree with `f` at the base point. -/
lemma helperForCorollary_23_5_2_closure_eq_at_point_of_euclideanSubgradient
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x xStar : Fin n → ℝ) (hsubE : IsEuclideanSubgradientAt f x xStar) :
    convexFunctionClosure f x = f x := by
  have hfyEq :
      FenchelYoungEqualityAt f x xStar :=
    ((euclidean_subgradient_iff_fenchel_supremum_attainment_and_fenchelYoung
      f hproper x xStar).1.out 0 3).1 hsubE
  have hfyEq' :
      f x + ERealConvex.fenchelConjugate f xStar = ((dotProduct x xStar : ℝ) : EReal) := by
    simpa [FenchelYoungEqualityAt] using hfyEq
  have hxFinite :=
    helperForTheorem_23_5_finiteAt_of_euclideanSubgradient f hproper x xStar hsubE
  have hconj_ne_top : ERealConvex.fenchelConjugate f xStar ≠ (⊤ : EReal) := by
    intro htop
    -- The Fenchel-Young equality has a finite right-hand side, so the conjugate cannot be `⊤`.
    have hsum_top : f x + ERealConvex.fenchelConjugate f xStar = (⊤ : EReal) := by
      rw [htop]
      exact (EReal.add_top_iff_ne_bot).2 hxFinite.2
    exact EReal.coe_ne_top (dotProduct x xStar) (hfyEq'.symm.trans hsum_top)
  have hconj_ne_bot : ERealConvex.fenchelConjugate f xStar ≠ (⊥ : EReal) := by
    intro hbot
    -- The same equality also rules out `⊥` for the conjugate term.
    have hsum_bot : f x + ERealConvex.fenchelConjugate f xStar = (⊥ : EReal) := by
      simp [hbot]
    exact EReal.coe_ne_bot (dotProduct x xStar) (hfyEq'.symm.trans hsum_bot)
  have hclosureProper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (convexFunctionClosure f) :=
    (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := f) hproper).1.2
  have hclosureFenchel :
      ((dotProduct x xStar : ℝ) : EReal) ≤
        convexFunctionClosure f x + ERealConvex.fenchelConjugate f xStar := by
    -- Apply Fenchel's inequality to `cl f`, then replace its conjugate by the original one.
    simpa [fenchelConjugate_eq_of_convexFunctionClosure (n := n) (f := f)] using
      (coordinate_fenchel_inequality (convexFunctionClosure f) hclosureProper x xStar)
  have hfx_le_hcl : f x ≤ convexFunctionClosure f x := by
    -- Cancel the common finite conjugate term on the right.
    have hsum_le :
        f x + ERealConvex.fenchelConjugate f xStar ≤
          convexFunctionClosure f x + ERealConvex.fenchelConjugate f xStar := by
      rw [hfyEq']
      exact hclosureFenchel
    exact
      (WithBot.add_le_add_iff_right'
        (a := f x) (b := convexFunctionClosure f x) (c := ERealConvex.fenchelConjugate f xStar)
        hconj_ne_bot hconj_ne_top).1 hsum_le
  -- Combine the reverse inequality above with the universal closure bound.
  exact le_antisymm ((convexFunctionClosure_le_self (f := f)) x) hfx_le_hcl

/-- Once `cl f` agrees with `f` at `x`, Theorem 23.5 identifies
their Euclidean subgradient conditions at that point. -/
lemma helperForCorollary_23_5_2_euclideanSubgradient_closure_iff_original
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x xStar : Fin n → ℝ) (hclx : convexFunctionClosure f x = f x) :
    IsEuclideanSubgradientAt (convexFunctionClosure f) x xStar ↔
      IsEuclideanSubgradientAt f x xStar := by
  -- Use the seven-way equivalence at the point of closure agreement.
  have hTFAE :=
    (euclidean_subgradient_iff_fenchel_supremum_attainment_and_fenchelYoung
      f hproper x xStar).2 hclx
  -- Item `7` is the closure-subgradient condition, while item `1` is the original one.
  simpa using hTFAE.out 6 0

/-- Pointwise equivalence of Euclidean subgradient predicates gives
equality of the corresponding dual-valued subdifferentials. -/
private lemma subgradients_eq_of_coordinate_iff
    {n : ℕ} (f g : (Fin n → ℝ) → EReal) (x : Fin n → ℝ)
    (hEq : ∀ xStar : Fin n → ℝ, IsEuclideanSubgradientAt f x xStar ↔ IsEuclideanSubgradientAt g x xStar) :
    subgradientInequalitySet f x = subgradientInequalitySet g x := by
  ext xDual
  -- Transport both membership statements through the Euclidean dot-product equivalence.
  constructor
  · intro hxDual
    have hxDual' :
        IsEuclideanSubgradientAt f x ((dotProductEquiv ℝ (Fin n)).symm xDual) := by
      simpa [IsEuclideanSubgradientAt] using hxDual
    have hxDual'' :
        IsEuclideanSubgradientAt g x ((dotProductEquiv ℝ (Fin n)).symm xDual) :=
      (hEq ((dotProductEquiv ℝ (Fin n)).symm xDual)).1 hxDual'
    simpa [IsEuclideanSubgradientAt] using hxDual''
  · intro hxDual
    have hxDual' :
        IsEuclideanSubgradientAt g x ((dotProductEquiv ℝ (Fin n)).symm xDual) := by
      simpa [IsEuclideanSubgradientAt] using hxDual
    have hxDual'' :
        IsEuclideanSubgradientAt f x ((dotProductEquiv ℝ (Fin n)).symm xDual) :=
      (hEq ((dotProductEquiv ℝ (Fin n)).symm xDual)).2 hxDual'
    simpa [IsEuclideanSubgradientAt] using hxDual''

/-- Convex closure preserves the value and the set of supporting slopes at a point with a subgradient. -/
theorem ERealConvex.closure_eq_and_subgradients_eq
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    (x : Fin n → ℝ) (hsub : Set.Nonempty (subgradientInequalitySet f x)) :
    convexFunctionClosure f x = f x ∧
      subgradientInequalitySet (convexFunctionClosure f) x = subgradientInequalitySet f x := by
  rcases hsub with ⟨xDual, hxDual⟩
  let xStar : Fin n → ℝ := (dotProductEquiv ℝ (Fin n)).symm xDual
  have hsubE : IsEuclideanSubgradientAt f x xStar := by
    -- Rewrite the dual witness in Euclidean coordinates.
    change dotProductEquiv ℝ (Fin n) xStar ∈ subgradientInequalitySet f x
    simpa [xStar] using hxDual
  have hclx :=
    helperForCorollary_23_5_2_closure_eq_at_point_of_euclideanSubgradient
      f hproper x xStar hsubE
  have hEq :
      ∀ yStar : Fin n → ℝ,
        IsEuclideanSubgradientAt (convexFunctionClosure f) x yStar ↔
          IsEuclideanSubgradientAt f x yStar := by
    intro yStar
    -- The closure and the original function now share the same Euclidean subgradients at `x`.
    exact
      helperForCorollary_23_5_2_euclideanSubgradient_closure_iff_original
        f hproper x yStar hclx
  refine ⟨hclx, ?_⟩
  -- Translate the Euclidean equivalence back to equality of the dual subdifferential sets.
  exact
    subgradients_eq_of_coordinate_iff
      (f := convexFunctionClosure f) (g := f) x hEq
