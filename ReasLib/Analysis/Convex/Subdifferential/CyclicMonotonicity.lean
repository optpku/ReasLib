/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import ReasLib.LinearAlgebra.Matrix.Dual
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Set.Graph
import ReasLib.Analysis.Convex.Subdifferential.Determination
import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
public import ReasLib.Analysis.Convex.Conjugate.CoordinateSubgradient
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Cyclic monotonicity of subdifferentials

A relation on a finite-dimensional real coordinate space is cyclically monotone if
every finite cycle of graph points has a nonpositive sum of pairings of each step
with its starting slope. The subgradient inequality gives this bound by telescoping
the differences of function values around the cycle.

Conversely, a cyclically monotone graph is contained in the coordinate
subdifferential of a closed proper convex potential. For a nonempty graph, the
construction takes a supremum of affine functions obtained from finite chains
starting at an anchor point and then takes its convex closure. The maximal
cyclically monotone graphs are exactly the full coordinate subdifferential graphs
of such potentials, which are unique up to a real additive constant.

The module also proves that addition of the two coordinates is injective on a
monotone graph. If this addition map is surjective, the relation is maximal
monotone.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 24.
-/

public section

open scoped BigOperators Pointwise

namespace ERealConvex

/-- A relation on real coordinate vectors is monotone when every pair of graph points
has nonnegative pairing between its input difference and its output difference. -/
@[expose] def IsMonotoneMultivaluedMapping {n : ℕ} (ρ : (Fin n → ℝ) → Set (Fin n → ℝ)) : Prop :=
  ∀ ⦃x₀ x₁ v₀ v₁ : Fin n → ℝ⦄, v₀ ∈ ρ x₀ → v₁ ∈ ρ x₁ →
    0 ≤ dotProduct (x₁ - x₀) (v₁ - v₀)

/-- In dimension one, monotonicity is characterized by the product of scalar differences. -/
theorem isMonotoneMultivaluedMapping_finOne_iff
    {ρ : (Fin 1 → ℝ) → Set (Fin 1 → ℝ)} :
    IsMonotoneMultivaluedMapping ρ ↔
      ∀ ⦃x₀ x₁ v₀ v₁ : Fin 1 → ℝ⦄, v₀ ∈ ρ x₀ → v₁ ∈ ρ x₁ →
        0 ≤ (x₁ 0 - x₀ 0) * (v₁ 0 - v₀ 0) := by
  simp [IsMonotoneMultivaluedMapping, dotProduct]

/-- The singleton fibers of a linear endomorphism are monotone exactly when its
quadratic pairing with every real coordinate vector is nonnegative. -/
theorem isMonotoneMultivaluedMapping_singleton_linearMap_iff
    {n : ℕ} (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    IsMonotoneMultivaluedMapping (fun x => ({T x} : Set (Fin n → ℝ))) ↔
      ∀ x, 0 ≤ dotProduct x (T x) := by
  constructor
  · intro h x
    simpa using h (x₀ := 0) (x₁ := x) (v₀ := T 0) (v₁ := T x) (by simp) (by simp)
  · intro h x₀ x₁ v₀ v₁ hv₀ hv₁
    rw [Set.mem_singleton_iff.mp hv₀, Set.mem_singleton_iff.mp hv₁, ← map_sub]
    exact h (x₁ - x₀)

/-- The cyclic successor index on a finite cycle of length `m + 1`. -/
private def cyclicSuccessor {m : ℕ} : Fin (m + 1) → Fin (m + 1) :=
  fun i => ⟨(i.1 + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- A multivalued mapping `ρ` from `ℝ^n` to `R^n` is cyclically monotone if,
for every finite family of pairs `(x_i, x_i*)` with `x_i* ∈ ρ(x_i)`, the cyclic sum
`Σ_i ⟨x_{i+1} - x_i, x_i*⟩`, where `x_{m+1} = x_0`, is nonpositive. -/
@[expose] def IsCyclicallyMonotone {n : ℕ} (ρ : (Fin n → ℝ) → Set (Fin n → ℝ)) : Prop :=
  ∀ m : ℕ,
    ∀ x xStar : Fin (m + 1) → Fin n → ℝ,
      (∀ i : Fin (m + 1), xStar i ∈ ρ (x i)) →
        Finset.univ.sum (fun i : Fin (m + 1) =>
          dotProduct (x ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ - x i)
            (xStar i)) ≤ 0


/-- A cyclically monotone relation is maximal when every cyclically monotone relation
containing its graph has the same graph. -/
@[expose] def IsMaximalCyclicallyMonotone {n : ℕ}
    (ρ : (Fin n → ℝ) → Set (Fin n → ℝ)) : Prop :=
  IsCyclicallyMonotone ρ ∧
    ∀ ⦃σ : (Fin n → ℝ) → Set (Fin n → ℝ)⦄,
      IsCyclicallyMonotone σ →
      SetValuedOperator.graph ρ ⊆ SetValuedOperator.graph σ →
      SetValuedOperator.graph σ = SetValuedOperator.graph ρ

/-- Cyclic monotonicity is preserved under pointwise restriction of a relation. -/
theorem IsCyclicallyMonotone.mono
    {n : ℕ} {ρ σ : (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hσ : IsCyclicallyMonotone σ) (hsubset : ∀ x, ρ x ⊆ σ x) :
    IsCyclicallyMonotone ρ :=
  fun m x v hv => hσ m x v (fun i => hsubset (x i) (hv i))

/-- Each supporting slope bounds its cycle edge by the corresponding value difference. -/
private theorem cycleEdge_le_valueDifference {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f)
    {x y v : Fin n → ℝ}
    (hv : v ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)) :
    (((dotProduct (y - x) v : ℝ) : EReal)) ≤ f y - f x := by
  have hxFinite :=
    finiteAt_of_subdiff_nonempty f hproper x ⟨dotProductEquiv ℝ (Fin n) v, hv⟩
  have hvSub := mem_subgradientInequalitySet.mp
    (show dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet f x from hv)
  -- Evaluate the subgradient inequality at `y` and isolate the linear edge term.
  exact
    (EReal.le_sub_iff_add_le
      (a := ((dotProduct (y - x) v : ℝ) : EReal))
      (b := f x) (c := f y)
      (Or.inl hxFinite.2) (Or.inl hxFinite.1)).2
      (by
        simpa [dotProductEquiv_apply_apply, dotProduct_comm, add_comm, add_left_comm, add_assoc]
          using hvSub y)

/-- Composing a finite sum with the cyclic successor does not
change the sum. -/
private lemma sum_cyclicSuccessor
    {m : ℕ} {α : Type*} [AddCommMonoid α] (ψ : Fin (m + 1) → α) :
    (∑ i, ψ (cyclicSuccessor i)) = ∑ i, ψ i := by
  have hcyclic : ∀ i : Fin (m + 1), cyclicSuccessor i = (finRotate (m + 1)) i := by
    intro i
    -- Identify `cyclicSuccessor` with the standard rotation permutation of `Fin (m + 1)`.
    calc
      cyclicSuccessor i = i + 1 := by
        by_cases hi : i = Fin.last m
        · subst hi
          ext
          simp [cyclicSuccessor]
        · have hne : (i : ℕ) ≠ m := by
            intro hval
            apply hi
            ext
            simp [Fin.last, hval]
          have hlt : (i : ℕ) + 1 < m + 1 :=
            Nat.succ_lt_succ (lt_of_le_of_ne (Nat.le_of_lt_succ i.is_lt) hne)
          ext
          simp [cyclicSuccessor, Nat.mod_eq_of_lt hlt, Fin.val_add_one_of_lt' hlt]
      _ = (finRotate (m + 1)) i := by
        symm
        exact finRotate_apply i
  -- Reindex the sum by the finite rotation permutation.
  simpa [hcyclic] using
    (Fintype.sum_equiv (finRotate (m + 1))
      (fun i => ψ (cyclicSuccessor i)) ψ
      (fun i => by simp [hcyclic i]))

/-- The sum of finite cyclic function-value differences
telescopes to zero. -/
private lemma sum_cyclicValueDifferences
    {n m : ℕ} (f : (Fin n → ℝ) → EReal)
    (x : Fin (m + 1) → Fin n → ℝ)
    (_hfinite : ∀ i, f (x i) ≠ (⊤ : EReal) ∧ f (x i) ≠ (⊥ : EReal)) :
    (∑ i, (((f (x (cyclicSuccessor i))).toReal - (f (x i)).toReal : ℝ))) = 0 := by
  -- Split the cyclic difference sum into successor and base sums.
  rw [Finset.sum_sub_distrib]
  -- Reindex the successor sum and cancel the two identical totals.
  rw [sum_cyclicSuccessor (fun i => (f (x i)).toReal)]
  simp

/-- If `f` is a proper convex function on `ℝ^n`, then, after identifying
subgradients with vectors in `ℝ^n` via `dotProductEquiv`, its subdifferential mapping is
cyclically monotone. -/
theorem isCyclicallyMonotone_subgradients {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    IsCyclicallyMonotone
      (fun x => ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)) := by
  intro m x xStar hmem
  have hfinite :
      ∀ i : Fin (m + 1), f (x i) ≠ (⊤ : EReal) ∧ f (x i) ≠ (⊥ : EReal) := by
    intro i
    -- Each selected subgradient makes the corresponding function value finite.
    exact
      finiteAt_of_subdiff_nonempty f hproper (x i)
        ⟨dotProductEquiv ℝ (Fin n) (xStar i), hmem i⟩
  have hedgeReal :
      ∀ i : Fin (m + 1),
        dotProduct (x (cyclicSuccessor i) - x i) (xStar i) ≤
          (f (x (cyclicSuccessor i))).toReal - (f (x i)).toReal := by
    intro i
    have hEdgeEReal :=
      cycleEdge_le_valueDifference
        (f := f) (hproper := hproper) (x := x i) (y := x (cyclicSuccessor i))
        (v := xStar i) (hmem i)
    have hnextFinite := hfinite (cyclicSuccessor i)
    have hiFinite := hfinite i
    have hEdgeRealEReal :
        (((dotProduct (x (cyclicSuccessor i) - x i) (xStar i) : ℝ) : EReal)) ≤
          ((((f (x (cyclicSuccessor i))).toReal - (f (x i)).toReal : ℝ) : ℝ) : EReal) := by
      -- Rewrite the finite function values as coerced reals to move the inequality into `ℝ`.
      simpa [EReal.coe_sub, EReal.coe_toReal hnextFinite.1 hnextFinite.2,
        EReal.coe_toReal hiFinite.1 hiFinite.2] using hEdgeEReal
    exact_mod_cast hEdgeRealEReal
  have hsum :
      (∑ i : Fin (m + 1), dotProduct (x (cyclicSuccessor i) - x i) (xStar i)) ≤
        ∑ i : Fin (m + 1),
          ((f (x (cyclicSuccessor i))).toReal - (f (x i)).toReal) := by
    -- Sum the edge inequalities around the whole finite cycle.
    exact Finset.sum_le_sum (fun i _ => hedgeReal i)
  -- The function-value differences telescope, leaving the desired nonpositive cyclic sum.
  calc
    (∑ i : Fin (m + 1), dotProduct (x (cyclicSuccessor i) - x i) (xStar i)) ≤
        ∑ i : Fin (m + 1),
          ((f (x (cyclicSuccessor i))).toReal - (f (x i)).toReal) :=
      hsum
    _ = 0 :=
      sum_cyclicValueDifferences f x hfinite



/-- If the graph of `ρ` is empty, the zero function already provides
the required closed proper convex potential. -/
private lemma exists_potential_of_emptyGraph
    {n : ℕ} {ρ : (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hempty : ∀ x : Fin n → ℝ, ρ x = ∅) :
    ∃ f : (Fin n → ℝ) → EReal,
      ERealFunction.ClosedConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
        ∀ x : Fin n → ℝ,
          ρ x ⊆ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  let f : (Fin n → ℝ) → EReal := fun _ => (0 : EReal)
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f :=
    properConvexFunctionOn_const (n := n) 0
  have hclosed : ERealFunction.ClosedConvexFunction f := by
    -- A finite constant function is lower semicontinuous, hence closed once properness is known.
    exact (properConvexFunction_closed_iff_lowerSemicontinuous hproper).2 lowerSemicontinuous_const
  have hsubset :
      ∀ x : Fin n → ℝ,
        ρ x ⊆ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
    intro x
    -- The empty graph branch has no subgradient obligations to discharge.
    rw [hempty x]
    simp
  exact ⟨f, hclosed, hproper, hsubset⟩

/-- The affine-tail value contributed by a finite graph chain based
at the anchor `a`. -/
private noncomputable def chainValue
    {n m : ℕ} (x xStar : Fin (m + 1) → Fin n → ℝ) (y : Fin n → ℝ) : EReal :=
  (∑ i : Fin m,
      (((dotProduct (x i.succ - x i.castSucc) (xStar i.castSucc) : ℝ)) : EReal)) +
    (((dotProduct (y - x (Fin.last m)) (xStar (Fin.last m)) : ℝ)) : EReal)

/-- The admissible affine-tail chain values used in Rockafellar's
path-supremum construction from the anchor `a`. -/
private def chainValues
    {n : ℕ} (ρ : (Fin n → ℝ) → Set (Fin n → ℝ)) (a y : Fin n → ℝ) : Set EReal :=
  {q : EReal | ∃ m : ℕ, ∃ x xStar : Fin (m + 1) → Fin n → ℝ,
      x 0 = a ∧
        (∀ i : Fin (m + 1), xStar i ∈ ρ (x i)) ∧
        q = chainValue x xStar y}

/-- Rockafellar's raw potential is the supremum of all admissible
affine-tail chain values based at the anchor `a`. -/
private noncomputable def pathSupremum
    {n : ℕ} (ρ : (Fin n → ℝ) → Set (Fin n → ℝ)) (a : Fin n → ℝ) : (Fin n → ℝ) → EReal :=
  fun y => sSup (chainValues ρ a y)

/-- Appending one more graph point adds exactly the expected affine
tail term to the chain value. -/
private lemma chainValue_snoc
    {n m : ℕ} (x xStar : Fin (m + 1) → Fin n → ℝ)
    (xNew v y : Fin n → ℝ) :
    chainValue (Fin.snoc x xNew) (Fin.snoc xStar v) y =
      chainValue x xStar xNew +
        (((dotProduct (y - xNew) v : ℝ)) : EReal) := by
  -- Split the appended chain into the original edges and the final new edge.
  rw [chainValue,
    chainValue, Fin.sum_univ_castSucc]
  -- The `Fin.snoc` identities identify the old part of the chain and isolate the new tail.
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc, Fin.succ_last, add_assoc]

/-- Once a chain contributes a value at `x`, appending a graph point
`(x, v)` produces the shifted affine-tail value at any `y`. -/
private lemma add_tail_mem_chainValues
    {n : ℕ} {ρ : (Fin n → ℝ) → Set (Fin n → ℝ)} {a x y v : Fin n → ℝ}
    (hv : v ∈ ρ x) {q : EReal}
    (hq : q ∈ chainValues ρ a x) :
    q + (((dotProduct (y - x) v : ℝ)) : EReal) ∈
      chainValues ρ a y := by
  rcases hq with ⟨m, xChain, xStarChain, hx0, hmem, rfl⟩
  -- Append the new graph point to the old admissible chain.
  refine ⟨m + 1, Fin.snoc xChain x, Fin.snoc xStarChain v, ?_, ?_, ?_⟩
  · -- The anchor point is unchanged by appending at the end.
    simpa using hx0
  · -- Every old graph membership is preserved, and the final point uses `hv`.
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simpa [Fin.snoc_last] using hv
    · intro j
      simpa [Fin.snoc_castSucc] using hmem j
  · -- The appended chain value is exactly the old value plus the new tail term.
    exact (chainValue_snoc xChain xStarChain x v y).symm

/-- The length-zero chain at the anchor gives the basic affine lower
bound for Rockafellar's raw potential. -/
private lemma seedValue_le_pathSupremum
    {n : ℕ} {ρ : (Fin n → ℝ) → Set (Fin n → ℝ)} {a aStar : Fin n → ℝ}
    (ha : aStar ∈ ρ a) (y : Fin n → ℝ) :
    (((dotProduct (y - a) aStar : ℝ)) : EReal) ≤
      pathSupremum ρ a y := by
  -- The length-zero chain contributes the affine seed value directly.
  refine le_sSup ?_
  refine ⟨0, (fun _ => a), (fun _ => aStar), rfl, ?_, ?_⟩
  · intro i
    simpa using ha
  · -- For the zero-length chain, the edge sum vanishes and only the affine tail remains.
    simp [chainValue]

/-- Coercing a finite real sum into `EReal` commutes with the sum. -/
private lemma coe_realSum
    {α : Type*} (s : Finset α) (f : α → ℝ) :
    (((Finset.sum s f : ℝ)) : EReal) = Finset.sum s (fun a => (((f a : ℝ)) : EReal)) := by
  classical
  -- Induct on the finite set and use that real coercions preserve addition in `EReal`.
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a t hat hrec
    simp [hat, hrec, EReal.coe_add]

/-- Evaluating a candidate chain at its anchor point reproduces the
cyclic sum of its graph edges. -/
private lemma cyclicSum_eq_chainValue
    {n m : ℕ} (x xStar : Fin (m + 1) → Fin n → ℝ) {a : Fin n → ℝ}
    (hx0 : x 0 = a) :
    (∑ i : Fin (m + 1),
        dotProduct (x (cyclicSuccessor i) - x i) (xStar i) : ℝ) =
      (∑ i : Fin m, dotProduct (x i.succ - x i.castSucc) (xStar i.castSucc)) +
        dotProduct (a - x (Fin.last m)) (xStar (Fin.last m)) := by
  -- Split off the final edge of the cyclic sum, so the remaining terms align with the chain edges.
  rw [Fin.sum_univ_castSucc]
  -- On `Fin.castSucc`, the cyclic successor is just the ordinary successor in the chain.
  simp_rw [show ∀ i : Fin m, cyclicSuccessor i.castSucc = i.succ by
    intro i
    ext
    simp [cyclicSuccessor]]
  -- The last cyclic edge closes the chain back to the anchor `a = x 0`.
  simp [hx0, cyclicSuccessor]

/-- The cyclic sum of the snoc-extended chain is the old candidate
value plus the closing anchor tail. -/
private lemma cyclicSum_snoc_eq_chainValue_add
    {n m : ℕ} (x xStar : Fin (m + 1) → Fin n → ℝ)
    {a : Fin n → ℝ} (hx0 : x 0 = a) (xNew v : Fin n → ℝ) :
    chainValue (Fin.snoc x xNew) (Fin.snoc xStar v) a =
      chainValue x xStar xNew +
        (((dotProduct (a - xNew) v : ℝ)) : EReal) := by
  -- The candidate-value append formula already specializes to the anchor evaluation.
  simpa using chainValue_snoc x xStar xNew v a

/-- Cyclic monotonicity bounds every Rockafellar candidate at `x` by
the affine functional determined by any graph point `(x, v)`. -/
private lemma chainValue_le_of_cyclicallyMonotone
    {n : ℕ} {ρ : (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hρ : IsCyclicallyMonotone ρ) {a x v : Fin n → ℝ} (hv : v ∈ ρ x) {q : EReal}
    (hq : q ∈ chainValues ρ a x) :
    q ≤ (((dotProduct (x - a) v : ℝ)) : EReal) := by
  rcases hq with ⟨m, xChain, xStarChain, hx0, hmem, rfl⟩
  let X : Fin (m + 2) → Fin n → ℝ := Fin.snoc xChain x
  let XStar : Fin (m + 2) → Fin n → ℝ := Fin.snoc xStarChain v
  have hreal :
      (∑ i : Fin m, dotProduct (xChain i.succ - xChain i.castSucc) (xStarChain i.castSucc)) +
          dotProduct (x - xChain (Fin.last m)) (xStarChain (Fin.last m)) ≤
        dotProduct (x - a) v := by
    have hX0 : X 0 = a := by
      -- The appended chain still starts at the same anchor.
      simp [X, hx0]
    have hcycle := hρ (m + 1) X XStar (by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · -- The newly appended graph point uses the given membership `hv`.
        simpa [X, XStar] using hv
      · intro j
        -- The original chain memberships are unchanged on the old indices.
        simpa [X, XStar] using hmem j)
    have hanchor :
        (∑ i : Fin (m + 2), dotProduct (X (cyclicSuccessor i) - X i) (XStar i) : ℝ) =
          (∑ i : Fin (m + 1), dotProduct (X i.succ - X i.castSucc) (XStar i.castSucc)) +
            dotProduct (a - X (Fin.last (m + 1))) (XStar (Fin.last (m + 1))) := by
      -- Rewrite the cyclic sum of the snoc-extended chain using the real anchor identity.
      exact cyclicSum_eq_chainValue
        (x := X) (xStar := XStar) (a := a) hX0
    have happend :
        (∑ i : Fin (m + 1), dotProduct (X i.succ - X i.castSucc) (XStar i.castSucc)) +
            dotProduct (a - X (Fin.last (m + 1))) (XStar (Fin.last (m + 1))) =
          ((∑ i : Fin m, dotProduct (xChain i.succ - xChain i.castSucc) (xStarChain i.castSucc)) +
              dotProduct (x - xChain (Fin.last m)) (xStarChain (Fin.last m))) +
            dotProduct (a - x) v := by
      -- Split the appended edge-sum into the old chain and the final closing edge.
      dsimp [X, XStar]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc, Fin.succ_last, add_assoc]
    have hsum :
        ((∑ i : Fin m, dotProduct (xChain i.succ - xChain i.castSucc) (xStarChain i.castSucc)) +
            dotProduct (x - xChain (Fin.last m)) (xStarChain (Fin.last m))) +
          dotProduct (a - x) v ≤ 0 := by
      rw [← happend, ← hanchor]
      exact hcycle
    have hdot : dotProduct (a - x) v = - dotProduct (x - a) v := by
      -- Expand the dot products coordinatewise to express the closing edge as the negative tail.
      unfold dotProduct
      simp_rw [Pi.sub_apply]
      have hterm : ∀ i : Fin n, (a i - x i) * v i = -((x i - a i) * v i) := by
        intro i
        ring
      simp_rw [hterm]
      rw [Finset.sum_neg_distrib]
    rw [hdot] at hsum
    linarith
  have hsumCoe :
      chainValue xChain xStarChain x =
        ((((∑ i : Fin m, dotProduct (xChain i.succ - xChain i.castSucc)
              (xStarChain i.castSucc)) +
            dotProduct (x - xChain (Fin.last m)) (xStarChain (Fin.last m)) : ℝ)) : EReal) := by
    -- Rewrite the candidate value as the `EReal` coercion of its real chain expression.
    rw [chainValue,
      ← coe_realSum
        (s := (Finset.univ : Finset (Fin m)))
        (f := fun i => dotProduct (xChain i.succ - xChain i.castSucc) (xStarChain i.castSucc)),
      EReal.coe_add]
  rw [hsumCoe]
  exact_mod_cast hreal

/-- Pointwise membership after adding a finite affine tail transports
to the corresponding `sSup` inequality. -/
private lemma sSup_add_le_of_add_mem
    (S T : Set EReal) (r : ℝ)
    (hmem : ∀ q : EReal, q ∈ S → q + ((r : ℝ) : EReal) ∈ T) :
    sSup S + ((r : ℝ) : EReal) ≤ sSup T := by
  have hs :
      sSup S ≤ sSup T - ((r : ℝ) : EReal) := by
    refine sSup_le ?_
    intro q hq
    -- Every element of `S` shifts into `T`, so it lies below the shifted supremum of `T`.
    exact
      (EReal.le_sub_iff_add_le
        (a := q) (b := ((r : ℝ) : EReal)) (c := sSup T)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).2
        (le_sSup (hmem q hq))
  -- Translate the shifted upper bound back into the desired additive form.
  exact
    (EReal.le_sub_iff_add_le
      (a := sSup S) (b := ((r : ℝ) : EReal)) (c := sSup T)
      (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).1 hs

/-- Appending one graph point yields the raw subgradient inequality
for Rockafellar's path-supremum potential. -/
private lemma mem_pathSupremum_subgradient
    {n : ℕ} {ρ : (Fin n → ℝ) → Set (Fin n → ℝ)} {a x v : Fin n → ℝ}
    (hv : v ∈ ρ x) :
    let g : (Fin n → ℝ) → EReal := pathSupremum ρ a
    dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet g x := by
  -- Unfold the raw potential and prove the subgradient inequality directly via `sSup`.
  change SatisfiesSubgradientInequality _ _ _
  intro y
  simpa [pathSupremum, dotProduct_comm] using
    sSup_add_le_of_add_mem
      (chainValues ρ a x)
      (chainValues ρ a y)
      (dotProduct (y - x) v)
      (fun q hq => add_tail_mem_chainValues hv hq)

/-- Every graph point of `ρ` gives a finite value and a genuine raw
subgradient of Rockafellar's supremum potential. -/
private lemma pathSupremum_finite_and_subgradient
    {n : ℕ} {ρ : (Fin n → ℝ) → Set (Fin n → ℝ)}
    {a aStar x v : Fin n → ℝ} (hρ : IsCyclicallyMonotone ρ) (ha : aStar ∈ ρ a)
    (hv : v ∈ ρ x) :
    let g : (Fin n → ℝ) → EReal := pathSupremum ρ a
    g x ≤ (((dotProduct (x - a) v : ℝ)) : EReal) ∧
      g x ≠ (⊤ : EReal) ∧
      g x ≠ (⊥ : EReal) ∧
      dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet g x := by
  let g : (Fin n → ℝ) → EReal := pathSupremum ρ a
  have hupper : g x ≤ (((dotProduct (x - a) v : ℝ)) : EReal) := by
    -- Every admissible candidate at `x` is bounded above by the affine functional from `(x, v)`.
    dsimp [g, pathSupremum]
    refine sSup_le ?_
    intro q hq
    exact chainValue_le_of_cyclicallyMonotone hρ hv hq
  have hlower : (((dotProduct (x - a) aStar : ℝ)) : EReal) ≤ g x := by
    -- The anchor seed chain still gives the textbook affine lower bound.
    simpa [g] using seedValue_le_pathSupremum ha x
  have hnotTop : g x ≠ (⊤ : EReal) := by
    intro hxTop
    have hEqTop : (((dotProduct (x - a) v : ℝ)) : EReal) = (⊤ : EReal) := by
      exact le_antisymm le_top (by simpa [hxTop] using hupper)
    exact EReal.coe_ne_top _ hEqTop
  have hnotBot : g x ≠ (⊥ : EReal) := by
    intro hxBot
    have hEqBot : (((dotProduct (x - a) aStar : ℝ)) : EReal) = (⊥ : EReal) := by
      exact le_antisymm (by simpa [hxBot] using hlower) bot_le
    exact EReal.coe_ne_bot _ hEqBot
  have hsub : dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet g x := by
    -- The raw subgradient inequality is independent of cyclic monotonicity and follows from
    -- append-candidate transport.
    simpa [g] using mem_pathSupremum_subgradient
      (ρ := ρ) (a := a) (x := x) hv
  exact ⟨hupper, hnotTop, hnotBot, hsub⟩

/-- Each fixed admissible chain contributes an affine function of the
endpoint, so its value at a convex combination is bounded by the matching convex combination of
endpoint upper bounds. -/
private lemma chainValue_convexCombination_le
    {n m : ℕ} (x xStar : Fin (m + 1) → Fin n → ℝ)
    {b μ0 μ1 : ℝ} {y0 y1 : Fin n → ℝ}
    (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h0 : chainValue x xStar y0 ≤ ((μ0 : ℝ) : EReal))
    (h1 : chainValue x xStar y1 ≤ ((μ1 : ℝ) : EReal)) :
    chainValue x xStar ((1 - b) • y0 + b • y1) ≤
      ((((1 - b) * μ0 + b * μ1 : ℝ)) : EReal) := by
  let c : ℝ := ∑ i : Fin m, dotProduct (x i.succ - x i.castSucc) (xStar i.castSucc)
  have hrepr :
      ∀ y : Fin n → ℝ,
        chainValue x xStar y =
          (((c + dotProduct (y - x (Fin.last m)) (xStar (Fin.last m)) : ℝ)) : EReal) := by
    intro y
    -- Separate the chain-dependent constant edge sum from the affine tail at `y`.
    dsimp [c, chainValue]
    calc
      (∑ i : Fin m,
          (((dotProduct (x i.succ - x i.castSucc) (xStar i.castSucc) : ℝ)) : EReal)) +
          (((dotProduct (y - x (Fin.last m)) (xStar (Fin.last m)) : ℝ)) : EReal) =
        ((((∑ i : Fin m, dotProduct (x i.succ - x i.castSucc) (xStar i.castSucc) : ℝ)) : EReal)) +
            (((dotProduct (y - x (Fin.last m)) (xStar (Fin.last m)) : ℝ)) : EReal) := by
              rw [← coe_realSum
                (s := (Finset.univ : Finset (Fin m)))
                (f := fun i => dotProduct (x i.succ - x i.castSucc) (xStar i.castSucc))]
      _ = (((c + dotProduct (y - x (Fin.last m)) (xStar (Fin.last m)) : ℝ)) : EReal) := by
            rw [EReal.coe_add]
  have h0' : c + dotProduct (y0 - x (Fin.last m)) (xStar (Fin.last m)) ≤ μ0 := by
    -- Convert the first endpoint bound from `EReal` back to the corresponding real inequality.
    rw [hrepr] at h0
    exact_mod_cast h0
  have h1' : c + dotProduct (y1 - x (Fin.last m)) (xStar (Fin.last m)) ≤ μ1 := by
    -- The second endpoint bound gives the same real inequality at `y1`.
    rw [hrepr] at h1
    exact_mod_cast h1
  rw [hrepr]
  -- The tail term is affine in `y`, so the midpoint estimate reduces to the two endpoint bounds.
  exact_mod_cast
    (show c + dotProduct (((1 - b) • y0 + b • y1) - x (Fin.last m)) (xStar (Fin.last m)) ≤
        (1 - b) * μ0 + b * μ1 by
      have htail :
          dotProduct (((1 - b) • y0 + b • y1) - x (Fin.last m)) (xStar (Fin.last m)) =
            (1 - b) * dotProduct (y0 - x (Fin.last m)) (xStar (Fin.last m)) +
              b * dotProduct (y1 - x (Fin.last m)) (xStar (Fin.last m)) := by
        -- Expand only the affine tail; the finite edge sum stays constant.
        calc
          dotProduct (((1 - b) • y0 + b • y1) - x (Fin.last m)) (xStar (Fin.last m)) =
              dotProduct
                ((1 - b) • (y0 - x (Fin.last m)) + b • (y1 - x (Fin.last m)))
                (xStar (Fin.last m)) := by
                  congr 1
                  ext i
                  simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
                  ring
          _ =
              (1 - b) * dotProduct (y0 - x (Fin.last m)) (xStar (Fin.last m)) +
                b * dotProduct (y1 - x (Fin.last m)) (xStar (Fin.last m)) := by
                  rw [dotProduct_comm, dotProduct_add, dotProduct_smul, dotProduct_smul]
                  simp [smul_eq_mul, dotProduct_comm, add_comm, add_left_comm, add_assoc]
      rw [htail]
      have hb0 : 0 ≤ 1 - b := by
        linarith
      have h0'' :
          (1 - b) *
              (c + dotProduct (y0 - x (Fin.last m)) (xStar (Fin.last m))) ≤
            (1 - b) * μ0 := by
        nlinarith
      have h1'' :
          b * (c + dotProduct (y1 - x (Fin.last m)) (xStar (Fin.last m))) ≤ b * μ1 := by
        nlinarith
      have hsum :=
        add_le_add h0'' h1''
      have hleft :
          (1 - b) * (c + dotProduct (y0 - x (Fin.last m)) (xStar (Fin.last m))) +
              b * (c + dotProduct (y1 - x (Fin.last m)) (xStar (Fin.last m))) =
            c +
              ((1 - b) * dotProduct (y0 - x (Fin.last m)) (xStar (Fin.last m)) +
                b * dotProduct (y1 - x (Fin.last m)) (xStar (Fin.last m))) := by
        ring
      have hright :
          (1 - b) * μ0 + b * μ1 =
            (1 - b) * μ0 + b * μ1 := rfl
      rw [hleft] at hsum
      simpa [hright] using hsum)

/-- Rockafellar's raw path-supremum potential is convex because it is
the pointwise supremum of the affine-tail functions attached to admissible chains. -/
private lemma pathSupremum_convex
    {n : ℕ} {ρ : (Fin n → ℝ) → Set (Fin n → ℝ)} {a : Fin n → ℝ} :
    ConvexFunction (pathSupremum ρ a) := by
  have hconvEpigraph :
      Convex ℝ
        (epigraph (Set.univ : Set (Fin n → ℝ))
          (pathSupremum ρ a)) := by
    intro p hp q hq α b hα hb hab
    have hαeq : α = 1 - b := by
      linarith
    have hb1 : b ≤ 1 := by
      linarith
    have hp' :
        pathSupremum ρ a p.1 ≤ (p.2 : EReal) := by
      simpa [epigraph] using hp.2
    have hq' :
        pathSupremum ρ a q.1 ≤ (q.2 : EReal) := by
      simpa [epigraph] using hq.2
    have hmix :
        pathSupremum ρ a ((1 - b) • p.1 + b • q.1) ≤
          ((((1 - b) * p.2 + b * q.2 : ℝ)) : EReal) := by
      -- Prove convexity directly on the epigraph by bounding each admissible
      -- chain at the mixed point using the same chain at the two endpoints.
      dsimp [pathSupremum]
      refine sSup_le ?_
      intro r hr
      rcases hr with ⟨m, xChain, xStarChain, hx0, hmem, rfl⟩
      have hpChain :
          chainValue xChain xStarChain p.1 ∈
            chainValues ρ a p.1 := by
        -- Reuse the same chain witness at the first endpoint.
        exact ⟨m, xChain, xStarChain, hx0, hmem, rfl⟩
      have hqChain :
          chainValue xChain xStarChain q.1 ∈
            chainValues ρ a q.1 := by
        -- The identical chain also belongs to the second endpoint candidate set.
        exact ⟨m, xChain, xStarChain, hx0, hmem, rfl⟩
      have hpBound :
          chainValue xChain xStarChain p.1 ≤
            ((p.2 : ℝ) : EReal) := by
        -- Endpoint values lie below the corresponding epigraph heights.
        exact le_trans (le_sSup hpChain) hp'
      have hqBound :
          chainValue xChain xStarChain q.1 ≤
            ((q.2 : ℝ) : EReal) := by
        -- The same argument bounds the second endpoint value.
        exact le_trans (le_sSup hqChain) hq'
      exact
        chainValue_convexCombination_le
          xChain xStarChain hb hb1 hpBound hqBound
    have hmem :
        (((1 - b) • p.1 + b • q.1), ((1 - b) * p.2 + b * q.2)) ∈
          epigraph (Set.univ : Set (Fin n → ℝ))
            (pathSupremum ρ a) := by
      -- The mixed point sits in the epigraph once the value bound is established.
      exact
        epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ)))
          (x := (1 - b) • p.1 + b • q.1) (μ := (1 - b) * p.2 + b * q.2) (by simp) hmix
    convert hmem using 1
    ext <;> simp [hαeq, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  simpa [ConvexFunction, ConvexFunctionOn] using hconvEpigraph

/-- Once the raw potential is known to be proper, every raw
subgradient at a graph point survives passage to the closure potential. -/
private lemma mem_closure_subgradient
    {n : ℕ} {ρ : (Fin n → ℝ) → Set (Fin n → ℝ)}
    {a aStar x v : Fin n → ℝ} (hρ : IsCyclicallyMonotone ρ) (ha : aStar ∈ ρ a)
    (hgproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (pathSupremum ρ a))
    (hv : v ∈ ρ x) :
    dotProductEquiv ℝ (Fin n) v ∈
      subgradientInequalitySet
        (convexFunctionClosure (pathSupremum ρ a)) x := by
  let g : (Fin n → ℝ) → EReal := pathSupremum ρ a
  have hraw :=
    pathSupremum_finite_and_subgradient
      (ρ := ρ) (a := a) (aStar := aStar) (x := x) (v := v) hρ ha hv
  dsimp [g] at hraw
  rcases hraw with ⟨_hupper, _hnotTop, _hnotBot, hsubRaw⟩
  have hsubne : Set.Nonempty (subgradientInequalitySet g x) := by
    -- The raw subgradient witness makes `x` a subdifferentiable point of `g`.
    exact ⟨dotProductEquiv ℝ (Fin n) v, hsubRaw⟩
  have hclosure :=
    ERealConvex.closure_eq_and_subgradients_eq g hgproper x hsubne
  -- Transport the witness through the closure equality of subdifferentials.
  rw [hclosure.2]
  exact hsubRaw

/-- Rockafellar's chain-supremum construction for a nonempty cyclically monotone graph
produces a closed proper convex potential whose Euclideanized subdifferential
contains `ρ` pointwise. -/
private lemma exists_potential_of_nonemptyGraph
    {n : ℕ} {ρ : (Fin n → ℝ) → Set (Fin n → ℝ)}
    (hρ : IsCyclicallyMonotone ρ) (hnonempty : ¬ ∀ x : Fin n → ℝ, ρ x = ∅) :
    ∃ f : (Fin n → ℝ) → EReal,
      ERealFunction.ClosedConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
        ∀ x : Fin n → ℝ,
          ρ x ⊆ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  classical
  -- Choose an anchor graph point from the nonempty graph.
  have hgraphNonempty : ∃ x : Fin n → ℝ, ∃ v : Fin n → ℝ, v ∈ ρ x := by
    by_contra hgraphEmpty
    apply hnonempty
    intro x
    apply Set.eq_empty_iff_forall_notMem.2
    intro v hv
    exact hgraphEmpty ⟨x, v, hv⟩
  rcases hgraphNonempty with ⟨a, aStar, ha⟩
  let g : (Fin n → ℝ) → EReal := pathSupremum ρ a
  have hgConv : ConvexFunction g := by
    simpa [g] using pathSupremum_convex (ρ := ρ) (a := a)
  have hanchor :=
    pathSupremum_finite_and_subgradient
      (ρ := ρ) (a := a) (aStar := aStar) (x := a) (v := aStar) hρ ha ha
  dsimp [g] at hanchor
  rcases hanchor with ⟨_hupperA, hnotTopA, hnotBotA, hsubA⟩
  have hgproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g := by
    -- The anchor subgradient makes the convex raw potential proper.
    exact
      ERealConvex.proper_of_mem_subdiff
        g hgConv a ⟨hnotTopA, hnotBotA⟩ (dotProductEquiv ℝ (Fin n) aStar) hsubA
  let f : (Fin n → ℝ) → EReal := convexFunctionClosure g
  have hclosure :=
    (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := g) hgproper).1
  refine ⟨f, hclosure.1, hclosure.2, ?_⟩
  intro x
  intro v hv
  change dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet f x
  -- Every graph point of `ρ` is already a raw subgradient, and closure preserves it.
  simpa [f, g] using
    mem_closure_subgradient
      (ρ := ρ) (a := a) (aStar := aStar) (x := x) (v := v) hρ ha hgproper hv

/-- A coordinate relation is cyclically monotone exactly when its fibers are contained in the
subgradient fibers of a closed proper convex extended-real-valued potential. -/
theorem exists_subgradientSuperset_iff_cyclicallyMonotone {n : ℕ}
    (ρ : (Fin n → ℝ) → Set (Fin n → ℝ)) :
    (∃ f : (Fin n → ℝ) → EReal,
      ERealFunction.ClosedConvexFunction f ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
        ∀ x : Fin n → ℝ,
          ρ x ⊆ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)) ↔
      IsCyclicallyMonotone ρ := by
  classical
  constructor
  · rintro ⟨f, _, hproper, hsubset⟩
    exact (isCyclicallyMonotone_subgradients f hproper).mono hsubset
  · intro hρ
    by_cases hempty : ∀ x : Fin n → ℝ, ρ x = ∅
    · exact exists_potential_of_emptyGraph hempty
    · exact exists_potential_of_nonemptyGraph hρ hempty

/-- The coordinate subdifferential of a closed proper convex potential is maximal cyclically monotone. -/
theorem isMaximalCyclicallyMonotone_subgradients
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hclosed : ERealFunction.ClosedConvexFunction f)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    IsMaximalCyclicallyMonotone
      (fun x : Fin n → ℝ =>
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)) := by
  constructor
  · exact isCyclicallyMonotone_subgradients f hproper
  · intro σ hσ hgraphSubset
    rcases
        (ERealConvex.exists_subgradientSuperset_iff_cyclicallyMonotone
          (ρ := σ)).2 hσ with
      ⟨g, hclosedG, hproperG, hsubset⟩
    have hsubsetFG : ∀ x : Fin n → ℝ,
        ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ⊆
          ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x) := by
      intro x v hv
      -- Read subdifferential-fiber membership as a graph point, then pass to the cyclically
      -- monotone supergraph `σ` and finally to the realizing potential `g`.
      have hp :
          (x, v) ∈
            SetValuedOperator.graph
              (fun y : Fin n → ℝ =>
                ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f y)) := by
        exact hv
      have hpσ : (x, v) ∈ SetValuedOperator.graph σ := hgraphSubset hp
      exact hsubset x (by exact hpσ)
    have hEqFibers :=
      subgradients_eq_of_subset
        f g hclosed hproper hclosedG hproperG hsubsetFG
    ext p
    constructor
    · intro hp
      have hpσ : p.2 ∈ σ p.1 := by
        simpa [SetValuedOperator.graph] using hp
      have hpMem : p.2 ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g p.1) :=
        hsubset p.1 hpσ
      -- Collapse the realizing supergraph back to the original graph using fiber equality.
      have hpMemF : p.2 ∈ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f p.1) := by
        simpa [hEqFibers p.1] using hpMem
      exact hpMemF
    · intro hp
      -- The original graph inclusion into `σ` was part of the maximality test data.
      exact hgraphSubset hp

/-- Maximal cyclically monotone mappings on real coordinate space are exactly the coordinate
subdifferentials of closed proper convex potentials. Two such potentials with equal fibers
differ everywhere by a real additive constant. -/
theorem isMaximalCyclicallyMonotone_iff_exists_subgradients_and_unique
    {n : ℕ} (ρ : (Fin n → ℝ) → Set (Fin n → ℝ)) :
    (IsMaximalCyclicallyMonotone ρ ↔
      ∃ f : (Fin n → ℝ) → EReal,
        ERealFunction.ClosedConvexFunction f ∧
          ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
          ∀ x : Fin n → ℝ,
            ρ x = ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)) ∧
      (∀ f g : (Fin n → ℝ) → EReal,
        ERealFunction.ClosedConvexFunction f →
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f →
        ERealFunction.ClosedConvexFunction g →
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g →
        (∀ x : Fin n → ℝ,
          ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) =
            ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet g x)) →
        ∃ α : ℝ, ∀ x : Fin n → ℝ,
          g x = f x + ((α : ℝ) : EReal)) := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro hmax
      rcases
          (ERealConvex.exists_subgradientSuperset_iff_cyclicallyMonotone
            (ρ := ρ)).2 hmax.1 with
        ⟨f, hclosed, hproper, hsubset⟩
      let σ : (Fin n → ℝ) → Set (Fin n → ℝ) :=
        fun x => ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)
      have hσMax : IsMaximalCyclicallyMonotone σ :=
        isMaximalCyclicallyMonotone_subgradients f hclosed hproper
      have hgraphSubset : SetValuedOperator.graph ρ ⊆ SetValuedOperator.graph σ := by
        -- The realizing subdifferential contains the graph of `ρ`.
        intro p hp
        exact hsubset p.1 hp
      have hgraphEq : SetValuedOperator.graph σ = SetValuedOperator.graph ρ :=
        hmax.2 hσMax.1 hgraphSubset
      refine ⟨f, hclosed, hproper, ?_⟩
      intro x
      ext v
      constructor
      · intro hv
        -- Read membership in the graph of `ρ`, then transport it through maximality equality.
        have hp : (x, v) ∈ SetValuedOperator.graph ρ := by
          exact hv
        have hp' : (x, v) ∈ SetValuedOperator.graph σ := by
          rw [hgraphEq]
          exact hp
        simpa [σ, SetValuedOperator.graph] using hp'
      · intro hv
        -- The converse transport along the same graph equality recovers the original fiber.
        have hp : (x, v) ∈ SetValuedOperator.graph σ := by
          simpa [σ, SetValuedOperator.graph] using hv
        have hp' : (x, v) ∈ SetValuedOperator.graph ρ := by
          rw [← hgraphEq]
          exact hp
        simpa [SetValuedOperator.graph] using hp'
    · intro hwitness
      rcases hwitness with ⟨f, hclosed, hproper, hEq⟩
      let σ : (Fin n → ℝ) → Set (Fin n → ℝ) :=
        fun x => ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)
      have hσMax : IsMaximalCyclicallyMonotone σ :=
        isMaximalCyclicallyMonotone_subgradients f hclosed hproper
      have hσρ : σ = ρ := by
        -- The witness already identifies the realized subdifferential with `ρ` fiberwise.
        funext x
        exact (hEq x).symm
      exact hσρ ▸ hσMax
  · intro f g hclosedF hproperF hclosedG hproperG hEq
    -- The uniqueness clause is exactly the dedicated additive-constant helper.
    exact
      exists_addReal_of_subgradients_eq
        f g hclosedF hproperF hclosedG hproperG hEq


/-- The coordinate subdifferential of a proper convex function is monotone. -/
theorem coordinateSubdifferential_monotone {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ProperConvexFunctionOn Set.univ f) :
    IsMonotoneMultivaluedMapping (fun x => {u | IsEuclideanSubgradientAt f x u}) := by
  intro x y u v hu hv
  have hcycle := isCyclicallyMonotone_subgradients f hf 1 ![x, y] ![u, v] (by
    intro i
    fin_cases i
    · exact hu
    · exact hv)
  have htwo : dotProduct y u + dotProduct x v ≤ dotProduct x u + dotProduct y v := by
    simpa [Fin.sum_univ_two] using hcycle
  simp only [dotProduct_sub, sub_dotProduct]
  linarith

/-- Graph addition is injective on a monotone relation on real coordinate vectors. -/
theorem IsMonotoneMultivaluedMapping.eq_of_add_eq {n : ℕ}
    {T : (Fin n → ℝ) → Set (Fin n → ℝ)} (hT : IsMonotoneMultivaluedMapping T)
    {x y u v : Fin n → ℝ} (hu : u ∈ T x) (hv : v ∈ T y)
    (hsum : x + u = y + v) : x = y ∧ u = v := by
  have hmono : 0 ≤ dotProduct (x - y) (u - v) := hT hv hu
  have hdiff : x - y = -(u - v) := by
    calc
      x - y = (x + u) - y - u := by abel
      _ = (y + v) - y - u := by rw [hsum]
      _ = -(u - v) := by abel
  rw [hdiff, neg_dotProduct] at hmono
  have hzero : dotProduct (u - v) (u - v) = 0 :=
    le_antisymm (neg_nonneg.mp hmono) (dotProduct_self_nonneg _)
  have huv : u = v := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hzero)
  exact ⟨add_right_cancel (by simpa only [huv] using hsum), huv⟩

/-- A monotone relation on real coordinate vectors is maximal if every vector is the sum of
the two coordinates of a point in its graph. -/
theorem IsMonotoneMultivaluedMapping.maximal_of_sum_surjective {n : ℕ}
    {T : (Fin n → ℝ) → Set (Fin n → ℝ)} (hT : IsMonotoneMultivaluedMapping T)
    (hsurj : ∀ z, ∃ x u, u ∈ T x ∧ z = x + u) :
    Maximal IsMonotoneMultivaluedMapping T := by
  refine ⟨hT, ?_⟩
  intro S hS hTS x u hu
  obtain ⟨y, v, hv, hsum⟩ := hsurj (x + u)
  obtain ⟨rfl, rfl⟩ := hS.eq_of_add_eq hu (hTS y hv) hsum
  exact hv

end ERealConvex
