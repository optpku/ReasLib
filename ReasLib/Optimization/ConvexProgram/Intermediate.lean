module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
public import Mathlib.Data.Matrix.Mul

/-! # Affine perturbations of intermediate convex programs -/

@[expose] public section

open scoped BigOperators Pointwise Matrix

namespace IntermediateProgram

/-- The affine data defining the intermediate program `(R)`: the objective datum
`(h₀, A₀, a₀, a₀*, α₀)` and the constraint data `(hᵢ, Aᵢ, aᵢ, aᵢ*, αᵢ)`. -/
structure Data (m n n0 : ℕ) (ni : Fin m → ℕ) where
  h0 : (Fin n0 → ℝ) → EReal
  A0 : Matrix (Fin n0) (Fin n) ℝ
  a0 : Fin n0 → ℝ
  a0Star : Fin n → ℝ
  α0 : ℝ
  h : ∀ i : Fin m, (Fin (ni i) → ℝ) → EReal
  A : ∀ i : Fin m, Matrix (Fin (ni i)) (Fin n) ℝ
  a : ∀ i : Fin m, Fin (ni i) → ℝ
  aStar : Fin m → Fin n → ℝ
  α : Fin m → ℝ

/-- The perturbation parameter `w = (u, p₀, …, p_m)` for the intermediate program `(R)`,
with `u = (v₁, …, v_m)`. -/
structure Parameter (m n n0 : ℕ) (ni : Fin m → ℕ) where
  v : Fin m → ℝ
  p0 : Fin n0 → ℝ
  p : ∀ i : Fin m, Fin (ni i) → ℝ

/-- The dual perturbation parameter `w* = (u*, p₀*, …, p_m*)` for the intermediate program `(R)`,
with `u* = (v₁*, …, v_m*)`. -/
structure DualParameter (m n n0 : ℕ) (ni : Fin m → ℕ) where
  vStar : Fin m → ℝ
  p0 : Fin n0 → ℝ
  p : ∀ i : Fin m, Fin (ni i) → ℝ

/-- The feasible set of the intermediate program at perturbation parameter `w`: the points `x`
satisfying `hᵢ(Aᵢ x + aᵢ - pᵢ) + ⟪aᵢ*, x⟫ + αᵢ ≤ vᵢ` for every constraint index `i`. -/
def feasibleSet {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (w : Parameter m n n0 ni) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin m,
    data.h i ((data.A i).mulVec x + data.a i - w.p i) +
        (((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal) ≤
      ((w.v i : ℝ) : EReal)}

/-- Membership in the perturbed feasible set is equivalent to satisfying each translated
constraint at its threshold. -/
theorem mem_feasibleSet {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni) (w : Parameter m n n0 ni) (x : Fin n → ℝ) :
    x ∈ feasibleSet data w ↔ ∀ i : Fin m,
      data.h i ((data.A i).mulVec x + data.a i - w.p i) +
          (((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal) ≤
        ((w.v i : ℝ) : EReal) :=
  Iff.rfl

/-- The bifunction adds the head value, the real affine offset, and the extended indicator
of the perturbed feasible set, in that order. On the feasible set it equals the head value
plus the affine offset. Outside that set it is `+∞` when the head value is different from `-∞`. -/
noncomputable def bifunction {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni) :
    Parameter m n n0 ni → (Fin n → ℝ) → EReal :=
  fun w x =>
    data.h0 (data.A0.mulVec x + data.a0 - w.p0) +
      (((data.a0Star ⬝ᵥ x : ℝ) + data.α0 : ℝ) : EReal) +
      extendedIndicator (feasibleSet data w) x

/-- The canonical pairing `⟪w, w*⟫` between an intermediate-program perturbation parameter and
its dual parameter. -/
def dualPairing {m n n0 : ℕ} {ni : Fin m → ℕ}
    (w : Parameter m n n0 ni)
    (wStar : DualParameter m n n0 ni) : ℝ :=
  (w.v ⬝ᵥ wStar.vStar : ℝ) + (w.p0 ⬝ᵥ wStar.p0 : ℝ) +
    ∑ i : Fin m, (w.p i ⬝ᵥ wStar.p i : ℝ)

/-- The adjoint value `(H_{x*}^*)(w*)` of the intermediate-program bifunction, defined by the
usual infimum formula for a convex bifunction. -/
noncomputable def adjoint {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni) :
    (Fin n → ℝ) → DualParameter m n n0 ni → EReal :=
  fun xStar wStar =>
    sInf (Set.range fun q : Parameter m n n0 ni × (Fin n → ℝ) =>
      bifunction data q.1 q.2 -
        (((q.2 ⬝ᵥ xStar : ℝ) : EReal)) +
        (((dualPairing q.1 wStar : ℝ) : EReal)))

/-- The dual balance covector sums the head affine covector, the multiplier-weighted
constraint covectors, and the transposed head and constraint images. -/
abbrev dualBalance
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (wStar : DualParameter m n n0 ni) : Fin n → ℝ :=
  data.a0Star + ∑ i : Fin m, (wStar.vStar i) • data.aStar i +
    (data.A0.transpose.mulVec wStar.p0) +
    ∑ i : Fin m, (data.A i).transpose.mulVec (wStar.p i)

/-- The feasibility conditions in the explicit adjoint formula for the intermediate program:
`v* ≥ 0` and `a₀* + ∑ᵢ vᵢ* aᵢ* + A₀* p₀* + ∑ᵢ Aᵢ* pᵢ* = x*`. -/
def dualFeasible {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni) (xStar : Fin n → ℝ)
    (wStar : DualParameter m n n0 ni) : Prop :=
  (∀ i : Fin m, 0 ≤ wStar.vStar i) ∧
    data.a0Star + ∑ i : Fin m, (wStar.vStar i) • data.aStar i +
        (data.A0.transpose.mulVec wStar.p0) +
        ∑ i : Fin m, (data.A i).transpose.mulVec (wStar.p i) = xStar

/-- The dual parameter is feasible precisely when its multipliers are nonnegative and
its balance covector equals the prescribed primal covector. -/
theorem dualFeasible_iff {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni) (xStar : Fin n → ℝ) (wStar : DualParameter m n n0 ni) :
    dualFeasible data xStar wStar ↔
      (∀ i : Fin m, 0 ≤ wStar.vStar i) ∧ dualBalance data wStar = xStar :=
  Iff.rfl

/-- Dual infeasibility is equivalent to a negative multiplier or a balance mismatch
with all multipliers nonnegative. -/
lemma not_dualFeasible_iff
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (xStar : Fin n → ℝ) (wStar : DualParameter m n n0 ni) :
    ¬ dualFeasible data xStar wStar ↔
      (∃ i : Fin m, wStar.vStar i < 0) ∨
        ((∀ i : Fin m, 0 ≤ wStar.vStar i) ∧
          dualBalance data wStar ≠ xStar) := by
  rw [dualFeasible_iff]
  constructor
  · intro hnotfeas
    by_cases hnonneg : ∀ i : Fin m, 0 ≤ wStar.vStar i
    · right
      refine ⟨hnonneg, ?_⟩
      -- On the nonnegative branch, the only way feasibility can fail is that the balance
      -- equation does not hold.
      intro hbalance
      exact hnotfeas ⟨hnonneg, hbalance⟩
    · left
      -- Negating the nonnegative branch produces the explicit negative multiplier witness.
      push_neg at hnonneg
      exact hnonneg
  · rintro (hneg | ⟨hnonneg, hbalance_ne⟩) hfeas
    · rcases hneg with ⟨i, hi⟩
      -- A negative multiplier coordinate contradicts the nonnegativity half of feasibility.
      exact not_lt_of_ge (hfeas.1 i) hi
    · -- On the nonnegative branch, the balance mismatch directly contradicts feasibility.
      exact hbalance_ne hfeas.2

/-- The explicit dual objective sums the affine block terms minus their Fenchel conjugates. In
`(hᵢ^* vᵢ^*)(pᵢ^*)`, the conjugate is taken after scaling the constraint function to
`y ↦ (vᵢ^* : EReal) * hᵢ(y)`. -/
noncomputable def dualObjective {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (wStar : DualParameter m n n0 ni) : EReal :=
  (((data.α0 : ℝ) : EReal) + ((data.a0 ⬝ᵥ wStar.p0 : ℝ) : EReal) -
      ERealConvex.fenchelConjugate data.h0 wStar.p0) +
    ∑ i : Fin m,
      ((((data.α i * wStar.vStar i : ℝ) : EReal) +
            ((data.a i ⬝ᵥ wStar.p i : ℝ) : EReal)) -
        ERealConvex.fenchelConjugate
          (fun y => (((wStar.vStar i : ℝ) : EReal) * data.h i y))
          (wStar.p i))

/-- The value of the dual program `(R*)`, expressed as the supremum of the explicit dual
objective over the feasible dual parameters. -/
noncomputable def dualValue {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni) : EReal :=
  sSup {v : EReal | ∃ wStar : DualParameter m n n0 ni,
    dualFeasible data (0 : Fin n → ℝ) wStar ∧
      v = dualObjective data wStar}

/-- The dual value is the supremum of the explicit objective values of perturbations
that are dual-feasible at the zero primal covector. -/
lemma dualValue_eq_sSup
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni) :
    dualValue data =
      sSup {v : EReal | ∃ wStar : DualParameter m n n0 ni,
        dualFeasible data (0 : Fin n → ℝ) wStar ∧
          v = dualObjective data wStar} := by
  -- This is the defining `sSup` expression for the dual value of the intermediate program.
  rfl

/-- The perturbation parameter obtained from a primal point `x` and
domain witnesses `y₀`, `yᵢ` by solving the affine relations `A₀ x + a₀ - p₀ = y₀` and
`Aᵢ x + aᵢ - pᵢ = yᵢ`. -/
noncomputable def parameterFromWitnesses
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (x : Fin n → ℝ) (y0 : Fin n0 → ℝ) (y : ∀ i : Fin m, Fin (ni i) → ℝ) :
    Parameter m n n0 ni :=
  { v := fun i =>
      (data.h i (y i) +
          ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal))).toReal
    p0 := data.A0.mulVec x + data.a0 - y0
    p := fun i => (data.A i).mulVec x + data.a i - y i }

/-- If each chosen constraint value `hᵢ(yᵢ)` differs from `+∞`, the translations that realize
the witnesses and the real parts of their affine constraint values make `x` feasible. -/
lemma mem_feasibleSet_parameterFromWitnesses
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    (x : Fin n → ℝ) (y0 : Fin n0 → ℝ) (y : ∀ i : Fin m, Fin (ni i) → ℝ)
    (hy : ∀ i : Fin m, data.h i (y i) ≠ (⊤ : EReal)) :
    x ∈ feasibleSet data
      (parameterFromWitnesses data x y0 y) := by
  -- Replacing each `pᵢ` by `Aᵢ x + aᵢ - yᵢ` turns the constraint expression back into `hᵢ(yᵢ)`,
  -- and the chosen `vᵢ` is the real part of that value.
  simp [feasibleSet]
  intro i
  have hArg :
      (data.A i).mulVec x + data.a i -
          (parameterFromWitnesses data x y0 y).p i = y i := by
    ext j
    simp [parameterFromWitnesses, sub_eq_add_neg,
      add_assoc, add_left_comm, add_comm]
  have hterm_ne_top :
      data.h i (y i) + ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal)) ≠ (⊤ : EReal) :=
    EReal.add_ne_top (hy i) (EReal.coe_ne_top _)
  -- The right-hand side is the `toReal` of that value, so `le_coe_toReal` yields the
  -- desired constraint inequality.
  rw [hArg]
  simpa [parameterFromWitnesses] using
    (EReal.le_coe_toReal
      (x := data.h i (y i) + ((((data.aStar i ⬝ᵥ x : ℝ) + data.α i : ℝ) : EReal)))
      hterm_ne_top)

/-- A constraint with full effective domain takes values strictly below positive infinity
at every point. -/
lemma constraint_lt_top_of_fullDomain
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (data : Data m n n0 ni)
    {i : Fin m} {y : Fin (ni i) → ℝ}
    (hdomi : effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) = Set.univ) :
    data.h i y < (⊤ : EReal) := by
  -- Rewriting the effective domain as `univ` turns every point into a finite domain point.
  have hy :
      y ∈ effectiveDomain (Set.univ : Set (Fin (ni i) → ℝ)) (data.h i) := by
    rw [hdomi]
    simp
  simpa [effectiveDomain_eq] using hy

/-- An infimum over perturbation parameters splits into nested infima over the
thresholds, the head translation, and the dependent constraint translations. -/
lemma iInf_parameter_eq
    {m n n0 : ℕ} {ni : Fin m → ℕ}
    (H : Parameter m n n0 ni → EReal) :
    (⨅ w : Parameter m n n0 ni, H w) =
      (⨅ v : Fin m → ℝ, ⨅ p0 : Fin n0 → ℝ, ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
        H { v := v, p0 := p0, p := p }) := by
  -- The structure infimum and the explicit block infimum dominate each other by evaluation.
  refine le_antisymm ?_ ?_
  · refine le_iInf ?_
    intro v
    refine le_iInf ?_
    intro p0
    refine le_iInf ?_
    intro p
    exact iInf_le H { v := v, p0 := p0, p := p }
  · refine le_iInf ?_
    intro w
    exact le_trans
      (iInf_le (fun v : Fin m → ℝ =>
        ⨅ p0 : Fin n0 → ℝ, ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
          H { v := v, p0 := p0, p := p }) w.v)
      (le_trans
        (iInf_le (fun p0 : Fin n0 → ℝ =>
          ⨅ p : ∀ i : Fin m, Fin (ni i) → ℝ,
            H { v := w.v, p0 := p0, p := p }) w.p0)
        (iInf_le (fun p : ∀ i : Fin m, Fin (ni i) → ℝ =>
          H { v := w.v, p0 := w.p0, p := p }) w.p))

end IntermediateProgram
