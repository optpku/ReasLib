/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.EffectiveDomain
public import ReasLib.Analysis.Convex.Perspective
public import ReasLib.Analysis.Convex.Square
public import ReasLib.Topology.Semicontinuity.EReal
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Algebra.Order.Field
public import ReasLib.Analysis.Convex.FunctionClosure
import Mathlib.Tactic.NormNum

/-!
# The positive reciprocal barrier

The reciprocal barrier takes the value `1 / x` for `x > 0` and `+∞` elsewhere.
Its real-height epigraph is the closed convex set of pairs `(x, y)` with
`x > 0` and `x * y ≥ 1`. The function is proper and lower semicontinuous,
while its effective domain is the open positive ray. It also arises as the
perspective of the square evaluated at a fixed numerator of one, formalized
as the adjoint of the square.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 7.
* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces* (2017), Chapter 8.
-/

@[expose] public section

noncomputable section

/-- The extended-real-valued barrier that equals `1 / x` on the positive ray and `∞` elsewhere. -/
def positive_reciprocal_barrier : ℝ → EReal :=
  fun x ↦ if 0 < x then ((1 / x : ℝ) : EReal) else ⊤

-- Proof sketch: this is the defining equation of `positive_reciprocal_barrier`.
/-- Evaluating `positive_reciprocal_barrier` at `x` gives its piecewise formula. -/
@[simp] theorem positive_reciprocal_barrier_apply (x : ℝ) :
    positive_reciprocal_barrier x = if 0 < x then ((1 / x : ℝ) : EReal) else ⊤ :=
  rfl

-- Proof sketch: simplify the defining `if` on the branch `0 < x`.
/-- On the positive ray, `positive_reciprocal_barrier` agrees with the finite branch `1 / x`. -/
theorem positive_reciprocal_barrier_of_pos {x : ℝ} (hx : 0 < x) :
    positive_reciprocal_barrier x = ((1 / x : ℝ) : EReal) := by
  simp [positive_reciprocal_barrier, hx]

-- Proof sketch: simplify the defining `if` on the complementary branch `x ≤ 0`.
/-- Outside the positive ray, `positive_reciprocal_barrier` takes the value `∞`. -/
theorem positive_reciprocal_barrier_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    positive_reciprocal_barrier x = ⊤ := by
  simp [positive_reciprocal_barrier, hx]

-- Proof sketch: unfold `positive_reciprocal_barrier`; for `x > 0` the value is the finite real
-- `1 / x`, while for `x ≤ 0` the value is `⊤`, so the finite-value locus is exactly `Set.Ioi 0`.
/-- The finite-value domain of `positive_reciprocal_barrier` is exactly the open ray `(0, ∞)`. -/
theorem positive_reciprocal_barrier_effective_domain_eq :
    effective_domain positive_reciprocal_barrier = Set.Ioi (0 : ℝ) := by
  -- Normalize the effective domain by splitting on the defining branch condition `0 < x`.
  ext x
  by_cases hx : 0 < x <;> simp [effective_domain, positive_reciprocal_barrier, hx]

/-- A real number lies in the effective domain of `positive_reciprocal_barrier` exactly when it is
positive. -/
@[simp] theorem mem_effective_domain_positive_reciprocal_barrier (x : ℝ) :
    x ∈ effective_domain positive_reciprocal_barrier ↔ 0 < x := by
  rw [positive_reciprocal_barrier_effective_domain_eq]
  rfl

-- Proof sketch: rewrite the effective domain using
-- `positive_reciprocal_barrier_effective_domain_eq`, then use that `Set.Ioi (0 : ℝ)` is open and
-- not closed in `ℝ`.
/-- The effective domain of `positive_reciprocal_barrier` is not closed. -/
theorem positive_reciprocal_barrier_effective_domain_not_closed :
    ¬ IsClosed (effective_domain positive_reciprocal_barrier) := by
  -- Rewrite to the open ray and use that its closure contains `0`.
  rw [positive_reciprocal_barrier_effective_domain_eq]
  intro hClosed
  have hmem : (0 : ℝ) ∈ Set.Ioi (0 : ℝ) := by
    rw [← hClosed.closure_eq, closure_Ioi]
    simp
  exact (lt_irrefl (0 : ℝ)) hmem

-- Proof sketch: split on the sign of `p.1`. For `p.1 ≤ 0`, the left side is impossible because
-- `positive_reciprocal_barrier p.1 = ⊤` cannot be bounded above by a real number. For `p.1 > 0`,
-- simplify the inequality `1 / p.1 ≤ p.2` by multiplying through by the positive factor `p.1`.
/-- The real epigraph of `positive_reciprocal_barrier` is the set
`{(x, y) | 0 < x ∧ 1 ≤ x * y}`. -/
theorem positive_reciprocal_barrier_real_epigraph_eq :
    realEpigraph positive_reciprocal_barrier =
      {p : ℝ × ℝ | 0 < p.1 ∧ (1 : ℝ) ≤ p.1 * p.2} := by
  ext p
  by_cases hx : 0 < p.1
  · -- On the positive branch, convert the `EReal` inequality back to a real inequality.
    constructor
    · intro hp
      have hp' : ((1 / p.1 : ℝ) : EReal) ≤ (p.2 : EReal) := by
        simpa [realEpigraph, positive_reciprocal_barrier, hx] using hp
      refine ⟨hx, ?_⟩
      have hp'' : (1 / p.1 : ℝ) ≤ p.2 := EReal.coe_le_coe_iff.mp hp'
      have : (1 : ℝ) ≤ p.2 * p.1 := (div_le_iff₀ hx).mp hp''
      simpa [mul_comm] using this
    · rintro ⟨_, hp⟩
      have hp' : (1 : ℝ) ≤ p.2 * p.1 := by
        simpa [mul_comm] using hp
      have hp'' : (1 / p.1 : ℝ) ≤ p.2 := (div_le_iff₀ hx).mpr hp'
      have hcoe : ((1 / p.1 : ℝ) : EReal) ≤ (p.2 : EReal) := EReal.coe_le_coe_iff.mpr hp''
      simpa [realEpigraph, positive_reciprocal_barrier, hx] using hcoe
  · -- On the nonpositive branch, the barrier value is `⊤`, so no real point lies above it.
    simp [realEpigraph, positive_reciprocal_barrier, hx]

/-- A point `(x, y)` lies in the real epigraph of `positive_reciprocal_barrier` exactly when
`x > 0` and `1 ≤ x * y`. -/
@[simp] theorem mem_realEpigraph_positive_reciprocal_barrier_iff (x y : ℝ) :
    (x, y) ∈ realEpigraph positive_reciprocal_barrier ↔ 0 < x ∧ (1 : ℝ) ≤ x * y := by
  rw [positive_reciprocal_barrier_real_epigraph_eq]
  rfl

-- Proof sketch: prove closedness for the canonical owner `realEpigraph positive_reciprocal_barrier`
-- either directly from `positive_reciprocal_barrier_real_epigraph_eq` and continuity of
-- multiplication, or via `lowerSemicontinuous_iff_isClosed_real_epigraph`.
/-- The real epigraph of the positive reciprocal barrier is closed, even though its
effective domain is the open ray `(0, ∞)`. -/
theorem positive_reciprocal_barrier_real_epigraph_is_closed :
    IsClosed (realEpigraph positive_reciprocal_barrier) := by
  -- First rewrite the epigraph to its geometric description of the reciprocal barrier.
  rw [positive_reciprocal_barrier_real_epigraph_eq]
  have hrewrite :
      {p : ℝ × ℝ | 0 < p.1 ∧ (1 : ℝ) ≤ p.1 * p.2} =
        {p : ℝ × ℝ | (0 : ℝ) ≤ p.1 ∧ (1 : ℝ) ≤ p.1 * p.2} := by
    ext p
    constructor
    · intro hp
      exact ⟨le_of_lt hp.1, hp.2⟩
    · intro hp
      change (0 : ℝ) ≤ p.1 ∧ (1 : ℝ) ≤ p.1 * p.2 at hp
      have hne : (0 : ℝ) ≠ p.1 := by
        intro hzero
        rw [← hzero] at hp
        norm_num at hp
      exact ⟨lt_of_le_of_ne hp.1 hne, hp.2⟩
  rw [hrewrite]
  -- The normalized set is an intersection of two closed half-space conditions.
  have hnonneg : IsClosed {p : ℝ × ℝ | (0 : ℝ) ≤ p.1} :=
    isClosed_le continuous_const continuous_fst
  have hmul : IsClosed {p : ℝ × ℝ | (1 : ℝ) ≤ p.1 * p.2} :=
    isClosed_le continuous_const (continuous_fst.mul continuous_snd)
  have hinter :
      IsClosed
        ({p : ℝ × ℝ | (0 : ℝ) ≤ p.1} ∩ {p : ℝ × ℝ | (1 : ℝ) ≤ p.1 * p.2}) :=
    hnonneg.inter hmul
  simpa [Set.ofPred_and] using hinter

-- Proof sketch: use the canonical equivalence between lower semicontinuity and closedness of the
-- epigraph in `ℝ × EReal`, or add the `⊤`-slice to the real epigraph and check that this enlarged
-- set is closed.
/-- The extended-real epigraph of `positive_reciprocal_barrier` is closed. -/
theorem positive_reciprocal_barrier_epigraph_is_closed :
    IsClosed {p : ℝ × EReal | positive_reciprocal_barrier p.1 ≤ p.2} := by
  -- Transport the real-epigraph result through the lower-semicontinuity equivalence.
  have h_lsc : LowerSemicontinuous positive_reciprocal_barrier := by
    rw [lowerSemicontinuous_iff_isClosed_real_epigraph]
    exact positive_reciprocal_barrier_real_epigraph_is_closed
  exact h_lsc.isClosed_epigraph

-- Proof sketch: apply `lowerSemicontinuous_iff_isClosed_epigraph` to
-- `positive_reciprocal_barrier_epigraph_is_closed`.
/-- The positive reciprocal barrier is lower semicontinuous. -/
theorem positive_reciprocal_barrier_lowerSemicontinuous :
    LowerSemicontinuous positive_reciprocal_barrier := by
  -- Reuse the closed real epigraph characterization already established above.
  rw [lowerSemicontinuous_iff_isClosed_real_epigraph]
  exact positive_reciprocal_barrier_real_epigraph_is_closed

/-- Both branches of the extended-real reciprocal barrier take values strictly above `-∞`. -/
theorem positive_reciprocal_barrier_value_mem_Ioi_bot (ξ : ℝ) :
    (⊥ : EReal) < if 0 < ξ then ((1 / ξ : ℝ) : EReal) else ⊤ := by
  by_cases hξ : 0 < ξ
  · simpa only [ite_eq_left hξ] using EReal.bot_lt_coe (1 / ξ)
  · simpa only [ite_eq_right hξ] using (bot_lt_top : (⊥ : EReal) < ⊤)

namespace ERealFunction

/-- The reciprocal barrier with values in `(-∞, +∞]`, equal to `1 / ξ` for positive `ξ`
and `+∞` for nonpositive `ξ`. -/
def positiveReciprocal : ℝ → Set.Ioi (⊥ : EReal) :=
  fun ξ ↦ ⟨positive_reciprocal_barrier ξ, positive_reciprocal_barrier_value_mem_Ioi_bot ξ⟩

/-- The extended-real reciprocal barrier equals the adjoint of the lifted square at every
real input. -/
theorem positiveReciprocal_eq_adjoint_square (ξ : ℝ) :
    (positiveReciprocal ξ : EReal) = (adjoint square ξ : EReal) := by
  change positive_reciprocal_barrier ξ = (adjoint square ξ : EReal)
  by_cases hξ : 0 < ξ
  · rw [positive_reciprocal_barrier_of_pos hξ, adjoint_apply_of_pos square hξ,
      square_apply, ← EReal.coe_mul]
    have hreal : ξ * (1 / ξ) ^ 2 = 1 / ξ := by
      rw [pow_two, ← mul_assoc, mul_one_div_cancel hξ.ne', one_mul]
    rw [hreal]
  · have hξ_nonpos := le_of_not_gt hξ
    rw [positive_reciprocal_barrier_of_nonpos hξ_nonpos, adjoint_apply_of_nonpos square hξ_nonpos]

end ERealFunction

/-- The real-height epigraph of the positive reciprocal barrier is convex. -/
theorem convex_realEpigraph_positive_reciprocal_barrier :
    Convex ℝ (realEpigraph positive_reciprocal_barrier) := by
  have hadjoint :
      positive_reciprocal_barrier = fun ξ ↦ (ERealFunction.adjoint ERealFunction.square ξ : EReal) :=
    funext ERealFunction.positiveReciprocal_eq_adjoint_square
  rw [hadjoint]
  exact ERealFunction.convex_realEpigraph_adjoint_of_isConvexOn_univ
    ERealFunction.square ERealFunction.square_isConvexOn_univ

/-- The reciprocal barrier satisfies Jensen's inequality for positive inputs and weights
strictly between zero and one. -/
theorem positive_reciprocal_barrier_jensen_of_pos {ξ₁ ξ₂ α : ℝ}
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hα₀ : 0 < α) (hα₁ : α < 1) :
    positive_reciprocal_barrier (α * ξ₁ + (1 - α) * ξ₂) ≤
      (α : EReal) * positive_reciprocal_barrier ξ₁ +
        (1 - α : EReal) * positive_reciprocal_barrier ξ₂ := by
  have hcoef : ((1 - α : ℝ) : EReal) = (1 - (α : EReal)) := by
    rw [EReal.coe_sub, EReal.coe_one]
  simpa only [smul_eq_mul, hcoef] using
    (ERealFunction.convex_epigraph_iff_jensen_on_dom positive_reciprocal_barrier).1
      convex_realEpigraph_positive_reciprocal_barrier
      ((mem_effective_domain_positive_reciprocal_barrier ξ₁).2 hξ₁)
      ((mem_effective_domain_positive_reciprocal_barrier ξ₂).2 hξ₂) hα₀ hα₁

/-- The extended-real reciprocal barrier satisfies Jensen's inequality for arbitrary real
inputs and every weight in `[0, 1]`. -/
theorem positive_reciprocal_barrier_jensen (ξ₁ ξ₂ α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    positive_reciprocal_barrier (α * ξ₁ + (1 - α) * ξ₂) ≤
      (α : EReal) * positive_reciprocal_barrier ξ₁ +
        (1 - α : EReal) * positive_reciprocal_barrier ξ₂ := by
  have hconv := ERealFunction.isConvex_of_convex_epigraph ERealFunction.positiveReciprocal
    convex_realEpigraph_positive_reciprocal_barrier
  simpa only [smul_eq_mul] using! hconv (x := ξ₁) (y := ξ₂) hα₀ hα₁

end

/-- The reciprocal barrier pulled back by coordinate evaluation has a convex real epigraph. -/
private lemma convexFunctionOn_inv_pos_aux :
    ConvexFunctionOn Set.univ (fun x : Fin 1 → ℝ =>
      if 0 < x 0 then ((1 / x 0 : ℝ) : EReal) else ⊤) := by
  let L : ((Fin 1 → ℝ) × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    ((LinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (LinearMap.fst ℝ (Fin 1 → ℝ) ℝ)).prod (LinearMap.snd ℝ (Fin 1 → ℝ) ℝ)
  rw [ConvexFunctionOn, epigraph_univ_eq_realEpigraph]
  exact convex_realEpigraph_positive_reciprocal_barrier.linear_preimage L

/-- The reciprocal on the positive coordinate ray, extended by top, is lower semicontinuous. -/
private lemma lowerSemicontinuous_inv_pos_aux :
    LowerSemicontinuous (fun x : Fin 1 → ℝ =>
      if 0 < x 0 then ((1 / x 0 : ℝ) : EReal) else ⊤) :=
  positive_reciprocal_barrier_lowerSemicontinuous.comp (continuous_apply (0 : Fin 1))

/-- The reciprocal barrier has effective domain given by positivity of the evaluated coordinate. -/
private lemma effectiveDomain_inv_pos_eq :
    effectiveDomain (Set.univ : Set (Fin 1 → ℝ))
        (fun x : Fin 1 → ℝ => if 0 < x 0 then ((1 / x 0 : ℝ) : EReal) else ⊤) =
      {x : Fin 1 → ℝ | 0 < x 0} := by
  rw [effectiveDomain_eq]
  ext x
  change (x ∈ Set.univ ∧ positive_reciprocal_barrier (x 0) < ⊤) ↔ 0 < x 0
  exact ⟨fun h => (mem_effective_domain_positive_reciprocal_barrier (x 0)).mp h.2,
    fun h => ⟨Set.mem_univ _, (mem_effective_domain_positive_reciprocal_barrier (x 0)).mpr h⟩⟩

/-- The positive coordinate half-line is not closed, as seen by pulling it back along the
continuous map sending each real to the corresponding constant coordinate function. -/
private lemma not_isClosed_effectiveDomain_inv_pos :
    ¬ IsClosed {x : Fin 1 → ℝ | 0 < x 0} := by
  intro hclosed
  have hcont : Continuous (fun r : ℝ => fun _ : Fin 1 => r) :=
    continuous_pi fun _ => continuous_id
  apply positive_reciprocal_barrier_effective_domain_not_closed
  rw [positive_reciprocal_barrier_effective_domain_eq]
  exact hclosed.preimage hcont

/-- The reciprocal of coordinate zero on its positive ray, extended by top elsewhere,
is closed convex. -/
theorem closedConvexFunction_inv_pos :
    ERealFunction.ClosedConvexFunction (fun x : (Fin 1 → Real) =>
      if 0 < x 0 then ((1 / (x 0) : Real) : EReal) else (⊤ : EReal)) := by
  exact ⟨convexFunctionOn_inv_pos_aux, lowerSemicontinuous_inv_pos_aux⟩

/-- There is a closed proper convex coordinate function with nonclosed effective domain,
witnessed in dimension one by the reciprocal barrier. -/
theorem exists_closed_proper_convexFunction_domain_not_closed :
    ∃ n : Nat, ∃ f : (Fin n → ℝ) → EReal,
      ERealFunction.ClosedConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
          ¬ IsClosed (effectiveDomain (S := (Set.univ : Set (Fin n → ℝ))) f) := by
  let f : (Fin 1 → ℝ) → EReal := fun x =>
    if 0 < x 0 then ((1 / x 0 : ℝ) : EReal) else ⊤
  refine ⟨1, f, closedConvexFunction_inv_pos, ?_, ?_⟩
  · have hconv_on : ConvexFunctionOn Set.univ f := by
      simpa [f] using convexFunctionOn_inv_pos_aux
    have hnonempty :
        Set.Nonempty (epigraph (Set.univ : Set (Fin 1 → Real)) f) := by
      refine ⟨((fun _ : Fin 1 => (1 : Real)), (1 : Real)), ?_⟩
      have hpos : 0 < (1 : Real) := by norm_num
      have hle : f (fun _ : Fin 1 => (1 : Real)) ≤ (1 : EReal) := by
        simp [f, hpos]
      have hmem :
          (fun _ : Fin 1 => (1 : Real)) ∈ (Set.univ : Set (Fin 1 → Real)) := by
        simp
      exact ⟨hmem, hle⟩
    have hbot : ∀ x ∈ (Set.univ : Set (Fin 1 → Real)), f x ≠ (⊥ : EReal) := by
      intro x _
      exact (positive_reciprocal_barrier_value_mem_Ioi_bot (x 0)).ne'
    exact ⟨hconv_on, hnonempty, hbot⟩
  · have hdom :
        effectiveDomain (S := (Set.univ : Set (Fin 1 → Real))) f =
          {x : Fin 1 → Real | 0 < x 0} := by
      simpa [f] using effectiveDomain_inv_pos_eq
    rw [hdom]
    exact not_isClosed_effectiveDomain_inv_pos
