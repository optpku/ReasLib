/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Siyuan Shao, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Polyhedral.Function
public import ReasLib.Analysis.Convex.ExtendedIndicator
public import ReasLib.Analysis.Convex.Polyhedral.FiniteGeneration
public import ReasLib.Data.EReal.RealBounds
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace.Blocks.DotProduct
import Mathlib.Tactic

/-!
# Max-affine representations of polyhedral convex functions

An extended-real function that never takes the value negative infinity is
polyhedral convex exactly when it admits a finite max-affine representation
with a polyhedral domain constraint. On the domain it is the supremum of the
affine pieces, expressed as a real supremum in Lean. An extended indicator
assigns positive infinity outside the domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 19.
-/

@[expose] public section

open scoped BigOperators Pointwise
open Topology

namespace PolyhedralConvexFunction

local notation "dotSublevel" => (fun (n : ℕ) (b : Fin n → ℝ) (β : ℝ) => Set.ofPred (fun x : Fin n → ℝ => x ⬝ᵥ b ≤ β))

private lemma coordinatePolyhedral_convex (n : ℕ) (C : Set (Fin n → ℝ))
    (h : IsPolyhedralConvexSet n C) : Convex ℝ C := h.convex

private lemma coordinatePolyhedral_inter {n : ℕ} {C D : Set (Fin n → ℝ)}
    (hC : IsPolyhedralConvexSet n C) (hD : IsPolyhedralConvexSet n D) : IsPolyhedralConvexSet n (C ∩ D) := by
  exact hC.inter hD


/-- every value of the max-affine-plus-indicator expression
is different from `⊥`. -/
private lemma rhsRepresentation_ne_bot
    {n k m : ℕ} {b : Fin m → Fin n → ℝ} {β : Fin m → ℝ} {x : Fin n → ℝ} :
    ((sSup {r : ℝ |
        ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
      extendedIndicator
        (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
          (∑ j, y j * b i j) ≤ β i})
        x ≠ (⊥ : EReal) := by
  by_cases hx : x ∈ ({y | ∀ i : Fin m, k ≤ (i : ℕ) →
      (∑ j, y j * b i j) ≤ β i} : Set (Fin n → ℝ))
  · simp [ hx]
  · simp [ hx]

/-- any function with the theorem's
max-affine-plus-indicator representation never takes the value `⊥`. -/
lemma representable_pointwise_ne_bot
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hrepr :
      ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        k ≤ m ∧
          f =
            (fun x =>
              ((sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧
                    r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                extendedIndicator
                  (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                    (∑ j, y j * b i j) ≤ β i})
                  x)) :
    ∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal) := by
  intro x
  rcases hrepr with ⟨k, m, b, β, _hk_le_m, hEq⟩
  subst hEq
  simpa using
    (rhsRepresentation_ne_bot (n := n) (k := k) (m := m)
      (b := b) (β := β) (x := x))

/-- the max-affine-plus-indicator schema is never the
constant `⊥` function. -/
private lemma constBot_ne_rhsRepresentation
    {n k m : ℕ} (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ) :
    (fun _ : Fin n → ℝ => (⊥ : EReal)) ≠
      (fun x =>
        ((sSup {r : ℝ |
            ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
          extendedIndicator
            (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
              (∑ j, y j * b i j) ≤ β i})
            x) := by
  intro hEq
  let rhs : (Fin n → ℝ) → EReal :=
    fun x =>
      ((sSup {r : ℝ |
          ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
        extendedIndicator
          (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i})
          x
  have hEqRhs : (fun _ : Fin n → ℝ => (⊥ : EReal)) = rhs := by
    simpa [rhs] using hEq
  have hRhsAtZero_ne_bot : rhs 0 ≠ (⊥ : EReal) := by
    simpa [rhs] using
      (rhsRepresentation_ne_bot (n := n) (k := k) (m := m)
        (b := b) (β := β) (x := 0))
  have hEqAtZero : (fun _ : Fin n → ℝ => (⊥ : EReal)) 0 = rhs 0 :=
    congrArg (fun g : (Fin n → ℝ) → EReal => g 0) hEqRhs
  have hRhsAtZero_eq_bot : rhs 0 = (⊥ : EReal) := by
    simpa using hEqAtZero.symm
  exact hRhsAtZero_ne_bot hRhsAtZero_eq_bot

/-- any function admitting the theorem's max-affine-plus-indicator
representation is not the constant bottom function. -/
private lemma representable_ne_constBot
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hrepr :
      ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        k ≤ m ∧
          f =
            (fun x =>
              ((sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧
                    r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                extendedIndicator
                  (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                    (∑ j, y j * b i j) ≤ β i})
                  x)) :
    f ≠ (fun _ : Fin n → ℝ => (⊥ : EReal)) := by
  intro hconst
  have hPointwise : ∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal) :=
    representable_pointwise_ne_bot (n := n) (f := f) hrepr
  have hAtZero : f 0 = (⊥ : EReal) := by
    simpa using congrArg (fun g : (Fin n → ℝ) → EReal => g 0) hconst
  exact (hPointwise 0) hAtZero

/-- a max-affine-plus-indicator representation yields both
pointwise non-`⊥` values and global non-constancy at `⊥`. -/
private lemma representation_implies_nonbot_and_ne_constBot
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hrepr :
      ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        k ≤ m ∧
          f =
            (fun x =>
              ((sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧
                    r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                extendedIndicator
                  (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                    (∑ j, y j * b i j) ≤ β i})
                  x)) :
    (∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal)) ∧
      f ≠ (fun _ : Fin n → ℝ => (⊥ : EReal)) := by
  refine ⟨?_, ?_⟩
  · exact representable_pointwise_ne_bot (n := n) (f := f) hrepr
  · exact representable_ne_constBot (n := n) (f := f) hrepr

/-- the constant function `x ↦ ⊥` satisfies
`IsPolyhedralConvexFunction` in the present formalization. -/
private lemma constBot_isPolyhedralConvexFunction
    (n : ℕ) :
    IsPolyhedralConvexFunction n (fun _ : Fin n → ℝ => (⊥ : EReal)) := by
  refine ⟨?_, ?_⟩
  · have hEpiUniv :
      epigraph (Set.univ : Set (Fin n → ℝ)) (fun _ : Fin n → ℝ => (⊥ : EReal)) =
        Set.univ := by
      ext p
      constructor
      · intro hp
        trivial
      · intro hp
        refine ⟨?_, ?_⟩
        · trivial
        · simp
    simpa [ConvexFunctionOn, hEpiUniv] using
      (convex_univ : Convex ℝ (Set.univ : Set ((Fin n → ℝ) × ℝ)))
  · classical
    let ι : Type := PEmpty
    let b : ι → Fin (n + 1) → ℝ := fun i => nomatch i
    let β : ι → ℝ := fun i => nomatch i
    have hPolyUniv : IsPolyhedralConvexSet (n + 1) (Set.univ : Set (Fin (n + 1) → ℝ)) := by
      refine ⟨ι, inferInstance, b, β, ?_⟩
      ext x
      simp [Set.mem_ofPred_eq, b, β]
    have hEpiUniv :
        epigraph (Set.univ : Set (Fin n → ℝ)) (fun _ : Fin n → ℝ => (⊥ : EReal)) =
          Set.univ := by
      ext p
      constructor
      · intro hp
        trivial
      · intro hp
        refine ⟨?_, ?_⟩
        · trivial
        · simp
    have hImageUnivCoord :
        ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) (fun _ : Fin n → ℝ => (⊥ : EReal))) =
          (Set.univ : Set (Fin (n + 1) → ℝ)) := by
      rw [hEpiUniv, Set.image_univ]
      exact Set.range_eq_univ.mpr (prodLinearEquiv_append_coord (n := n)).surjective
    have hpolyCoord :
        IsPolyhedralConvexSet (n + 1)
          ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) (fun _ : Fin n → ℝ => (⊥ : EReal))) := by
      simpa [hImageUnivCoord] using hPolyUniv
    exact hpolyCoord

/-- the constant function `x ↦ ⊥` cannot be represented by the
max-affine-plus-indicator normal form from the theorem statement. -/
private lemma constBot_not_representable
    (n : ℕ) :
    ¬ ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        k ≤ m ∧
          (fun _ : Fin n → ℝ => (⊥ : EReal)) =
            (fun x =>
              ((sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧
                    r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                extendedIndicator
                  (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                    (∑ j, y j * b i j) ≤ β i})
                  x) := by
  intro hrepr
  have hPointwise :
      ∀ x : Fin n → ℝ,
        (fun _ : Fin n → ℝ => (⊥ : EReal)) x ≠ (⊥ : EReal) :=
    representable_pointwise_ne_bot
      (n := n) (f := (fun _ : Fin n → ℝ => (⊥ : EReal))) hrepr
  exact (hPointwise 0) rfl

/-- the constant function `x ↦ ⊥` provides both sides of
the counterexample data used to refute the biconditional schema. -/
private lemma constBot_counterexample_data
    (n : ℕ) :
    IsPolyhedralConvexFunction n (fun _ : Fin n → ℝ => (⊥ : EReal)) ∧
      ¬ ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
          k ≤ m ∧
            (fun _ : Fin n → ℝ => (⊥ : EReal)) =
              (fun x =>
                ((sSup {r : ℝ |
                    ∃ i : Fin m, (i : ℕ) < k ∧
                      r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                  extendedIndicator
                    (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                      (∑ j, y j * b i j) ≤ β i})
                    x) := by
  refine ⟨?_, ?_⟩
  · exact constBot_isPolyhedralConvexFunction n
  · exact constBot_not_representable n

/-- if the biconditional schema is assumed at a fixed
polyhedral-convex function `f`, then `f` must be pointwise non-`⊥`. -/
private lemma schema_at_polyhedral_function_implies_pointwise_ne_bot
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hSchemaAtF :
      IsPolyhedralConvexFunction n f ↔
        ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
          k ≤ m ∧
            f =
              (fun x =>
                ((sSup {r : ℝ |
                    ∃ i : Fin m, (i : ℕ) < k ∧
                      r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                  extendedIndicator
                    (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                      (∑ j, y j * b i j) ≤ β i})
                    x))
    (hPoly : IsPolyhedralConvexFunction n f) :
    ∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal) := by
  have hrepr :
      ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        k ≤ m ∧
          f =
            (fun x =>
              ((sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧
                    r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                extendedIndicator
                  (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                    (∑ j, y j * b i j) ≤ β i})
                  x) :=
    hSchemaAtF.mp hPoly
  exact representable_pointwise_ne_bot (n := n) (f := f) hrepr

/-- the constant-`⊥` instance of the biconditional schema
forces a contradiction with pointwise non-`⊥`. -/
private lemma constBot_schema_implies_false
    (n : ℕ)
    (hSchemaAtConstBot :
      IsPolyhedralConvexFunction n (fun _ : Fin n → ℝ => (⊥ : EReal)) ↔
        ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
          k ≤ m ∧
            (fun _ : Fin n → ℝ => (⊥ : EReal)) =
              (fun x =>
                ((sSup {r : ℝ |
                    ∃ i : Fin m, (i : ℕ) < k ∧
                      r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                  extendedIndicator
                    (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                      (∑ j, y j * b i j) ≤ β i})
                    x)) :
    False := by
  have hPolyConstBot :
      IsPolyhedralConvexFunction n (fun _ : Fin n → ℝ => (⊥ : EReal)) :=
    constBot_isPolyhedralConvexFunction n
  have hPointwiseNonBotConstBot :
      ∀ x : Fin n → ℝ,
        (fun _ : Fin n → ℝ => (⊥ : EReal)) x ≠ (⊥ : EReal) :=
    schema_at_polyhedral_function_implies_pointwise_ne_bot
      (n := n) (f := (fun _ : Fin n → ℝ => (⊥ : EReal)))
      hSchemaAtConstBot hPolyConstBot
  exact (hPointwiseNonBotConstBot 0) rfl

/-- instantiating the theorem schema at the constant-`⊥`
function yields a contradiction in the current `EReal` formalization. -/
private lemma constBot_breaks_biconditional
    (n : ℕ) :
    ¬
      (IsPolyhedralConvexFunction n (fun _ : Fin n → ℝ => (⊥ : EReal)) ↔
        ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
          k ≤ m ∧
            (fun _ : Fin n → ℝ => (⊥ : EReal)) =
              (fun x =>
                ((sSup {r : ℝ |
                    ∃ i : Fin m, (i : ℕ) < k ∧
                      r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                  extendedIndicator
                    (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                      (∑ j, y j * b i j) ≤ β i})
                    x)) := by
  intro hiff
  exact constBot_schema_implies_false n hiff

/-- in each fixed dimension `n`, the constant-`⊥`
function is an explicit witness where the biconditional schema fails. -/
private lemma exists_function_counterexample_at_dimension
    (n : ℕ) :
    ∃ f : (Fin n → ℝ) → EReal,
      ¬
        (IsPolyhedralConvexFunction n f ↔
          ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
            k ≤ m ∧
              f =
                (fun x =>
                  ((sSup {r : ℝ |
                      ∃ i : Fin m, (i : ℕ) < k ∧
                        r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                    extendedIndicator
                      (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                        (∑ j, y j * b i j) ≤ β i})
                      x)) := by
  refine ⟨(fun _ : Fin n → ℝ => (⊥ : EReal)), ?_⟩
  exact constBot_breaks_biconditional n

/-- the target biconditional schema cannot hold for all
functions `f : ℝ^n → EReal`, since it fails at the constant-`⊥` function. -/
private lemma not_forall_function_schema
    (n : ℕ) :
    ¬
      (∀ f : (Fin n → ℝ) → EReal,
        IsPolyhedralConvexFunction n f ↔
          ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
            k ≤ m ∧
              f =
                (fun x =>
                  ((sSup {r : ℝ |
                      ∃ i : Fin m, (i : ℕ) < k ∧
                        r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                    extendedIndicator
                      (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                        (∑ j, y j * b i j) ≤ β i})
                      x)) := by
  intro hAll
  rcases exists_function_counterexample_at_dimension n with ⟨f, hf⟩
  exact hf (hAll f)

/-- a concrete `(n, f)` witness shows the target schema
fails at the constant-`⊥` function. -/
private lemma exists_counterexample_to_schema :
    ∃ n : ℕ, ∃ f : (Fin n → ℝ) → EReal,
      ¬
        (IsPolyhedralConvexFunction n f ↔
          ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
            k ≤ m ∧
              f =
                (fun x =>
                  ((sSup {r : ℝ |
                      ∃ i : Fin m, (i : ℕ) < k ∧
                        r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                    extendedIndicator
                      (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                        (∑ j, y j * b i j) ≤ β i})
                      x)) := by
  refine ⟨0, ?_⟩
  refine ⟨(fun _ : Fin 0 → ℝ => (⊥ : EReal)), ?_⟩
  exact constBot_breaks_biconditional 0

/-- if the biconditional schema held for all dimensions and
functions, it would contradict the explicit counterexample. -/
private lemma global_schema_implies_false
    (hGlobal :
      ∀ n : ℕ, ∀ f : (Fin n → ℝ) → EReal,
        IsPolyhedralConvexFunction n f ↔
          ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
            k ≤ m ∧
              f =
                (fun x =>
                  ((sSup {r : ℝ |
                      ∃ i : Fin m, (i : ℕ) < k ∧
                        r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                    extendedIndicator
                      (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                        (∑ j, y j * b i j) ≤ β i})
                      x)) :
    False := by
  rcases exists_counterexample_to_schema with ⟨n, f, hNotSchema⟩
  exact hNotSchema (hGlobal n f)

/-- a theorem-schema claiming the biconditional for all dimensions
and functions is refuted by the constant-`⊥` counterexample. -/
private lemma no_global_theorem_schema :
    ¬
      (∀ n : ℕ, ∀ f : (Fin n → ℝ) → EReal,
        IsPolyhedralConvexFunction n f ↔
          ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
            k ≤ m ∧
              f =
                (fun x =>
                  ((sSup {r : ℝ |
                      ∃ i : Fin m, (i : ℕ) < k ∧
                        r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                    extendedIndicator
                      (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                        (∑ j, y j * b i j) ≤ β i})
                      x)) := by
  intro hGlobal
  exact global_schema_implies_false hGlobal

/-- the finite family of affine-epigraph inequalities
with normals `(b_i, -1)` defines a polyhedral set in `ℝ^(n+1)`. -/
private lemma affineConstraintSet_polyhedral
    {n k m : ℕ} (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ) :
    IsPolyhedralConvexSet (n + 1)
      {z : Fin (n + 1) → ℝ |
        ∀ i : Fin m, (i : ℕ) < k →
          dotProduct z (Fin.cases (-1 : ℝ) (b i)) ≤ β i} := by
  classical
  let bAff : Fin m → Fin (n + 1) → ℝ :=
    fun i => if hik : (i : ℕ) < k then Fin.cases (-1 : ℝ) (b i) else 0
  let βAff : Fin m → ℝ :=
    fun i => if hik : (i : ℕ) < k then β i else 0
  refine ⟨Fin m, inferInstance, bAff, βAff, ?_⟩
  ext z
  constructor
  · intro hz
    refine Set.mem_iInter.2 ?_
    intro i
    by_cases hik : (i : ℕ) < k
    · have hineq : dotProduct z (Fin.cases (-1 : ℝ) (b i)) ≤ β i := hz i hik
      simpa [bAff, βAff, hik, Set.mem_ofPred_eq] using hineq
    · have htriv : dotProduct z (0 : Fin (n + 1) → ℝ) ≤ (0 : ℝ) := by
        simp
      simp [bAff, βAff, hik, Set.mem_ofPred_eq] at htriv ⊢
  · intro hz i hik
    have hzi : z ∈ dotSublevel (n + 1) (bAff i) (βAff i) :=
      Set.mem_iInter.1 hz i
    simpa [bAff, βAff, hik, Set.mem_ofPred_eq] using hzi

/-- the finite family of domain inequalities
with normals `(b_i, 0)` defines a polyhedral set in `ℝ^(n+1)`. -/
private lemma liftedIndicatorConstraintSet_polyhedral
    {n k m : ℕ} (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ) :
    IsPolyhedralConvexSet (n + 1)
      {z : Fin (n + 1) → ℝ |
        ∀ i : Fin m, k ≤ (i : ℕ) →
          dotProduct z (Fin.cases (0 : ℝ) (b i)) ≤ β i} := by
  classical
  let bDom : Fin m → Fin (n + 1) → ℝ :=
    fun i => if hki : k ≤ (i : ℕ) then Fin.cases (0 : ℝ) (b i) else 0
  let βDom : Fin m → ℝ :=
    fun i => if hki : k ≤ (i : ℕ) then β i else 0
  refine ⟨Fin m, inferInstance, bDom, βDom, ?_⟩
  ext z
  constructor
  · intro hz
    refine Set.mem_iInter.2 ?_
    intro i
    by_cases hki : k ≤ (i : ℕ)
    · have hineq : dotProduct z (Fin.cases (0 : ℝ) (b i)) ≤ β i := hz i hki
      simpa [bDom, βDom, hki, Set.mem_ofPred_eq] using hineq
    · have htriv : dotProduct z (0 : Fin (n + 1) → ℝ) ≤ (0 : ℝ) := by
        simp
      simp [bDom, βDom, hki, Set.mem_ofPred_eq] at htriv ⊢
  · intro hz i hki
    have hzi : z ∈ dotSublevel (n + 1) (bDom i) (βDom i) :=
      Set.mem_iInter.1 hz i
    simpa [bDom, βDom, hki, Set.mem_ofPred_eq] using hzi

/-- intersecting the affine-epigraph and lifted-domain
constraint families yields a polyhedral set in `ℝ^(n+1)`. -/
private lemma liftedConstraintIntersection_polyhedral
    {n k m : ℕ} (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ) :
    IsPolyhedralConvexSet (n + 1)
      ({z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, (i : ℕ) < k →
            dotProduct z (Fin.cases (-1 : ℝ) (b i)) ≤ β i} ∩
        {z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, k ≤ (i : ℕ) →
            dotProduct z (Fin.cases (0 : ℝ) (b i)) ≤ β i}) := by
  exact
    coordinatePolyhedral_inter
      (affineConstraintSet_polyhedral (n := n) (k := k) (m := m)
        b β)
      (liftedIndicatorConstraintSet_polyhedral
        (n := n) (k := k) (m := m) b β)

/-- if the transformed epigraph image is empty, then `f`
admits the max-affine-plus-indicator representation (the `f = ⊤` branch). -/
private lemma empty_transformedEpigraph_implies_representation
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hEmpty :
      ((fun p => prodLinearEquiv_append (n := n) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) = ∅) :
    ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
      k ≤ m ∧
        f =
          fun x =>
            ((sSup {r : ℝ |
                ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
              extendedIndicator
                (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                  (∑ j, y j * b i j) ≤ β i})
                x := by
  have hfTop : ∀ x : Fin n → ℝ, f x = (⊤ : EReal) := by
    intro x
    by_contra hNotTop
    have hExistsMu : ∃ μ : ℝ, f x ≤ (μ : EReal) := by
      by_cases hBot : f x = (⊥ : EReal)
      · refine ⟨0, ?_⟩
        simp [hBot]
      · refine ⟨(f x).toReal, ?_⟩
        have hcoe : (((f x).toReal : ℝ) : EReal) = f x := by
          simpa using (EReal.coe_toReal hNotTop hBot)
        simp [hcoe]
    rcases hExistsMu with ⟨μ, hle⟩
    have hmemEpi : (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
      exact (mem_epigraph_univ_iff (f := f)).2 hle
    have hmemImage :
        (prodLinearEquiv_append (n := n)) (x, μ) ∈
          ((fun p => prodLinearEquiv_append (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
      exact ⟨(x, μ), hmemEpi, rfl⟩
    have hnotMem :
        (prodLinearEquiv_append (n := n)) (x, μ) ∉
          ((fun p => prodLinearEquiv_append (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
      simp [hEmpty]
    exact hnotMem hmemImage
  have hfConstTop : f = (fun _ : Fin n → ℝ => (⊤ : EReal)) := by
    funext x
    exact hfTop x
  refine ⟨0, 1, (fun _ _ => (0 : ℝ)), (fun _ => (-1 : ℝ)), Nat.zero_le 1, ?_⟩
  calc
    f = (fun _ : Fin n → ℝ => (⊤ : EReal)) := hfConstTop
    _ =
      (fun x =>
        ((sSup {r : ℝ |
            ∃ i : Fin 1, (i : ℕ) < 0 ∧ r = (∑ j, x j * (0 : ℝ)) - (-1 : ℝ)} : ℝ) : EReal) +
          extendedIndicator
            (C := {y : Fin n → ℝ | ∀ i : Fin 1, 0 ≤ (i : ℕ) →
              (∑ j, y j * (0 : ℝ)) ≤ (-1 : ℝ)})
            x) := by
          funext x
          simp

/-- in the forward direction, the empty transformed-epigraph
branch is discharged by the dedicated `f = ⊤` representation lemma. -/
private lemma polyhedral_nonbot_implies_representation_of_empty_transformedEpigraph
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (_hpolyNonbot :
      IsPolyhedralConvexFunction n f ∧
        (∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal)))
    (hEmpty :
      ((fun p => prodLinearEquiv_append (n := n) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) = ∅) :
    ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
      k ≤ m ∧
        f =
          fun x =>
            ((sSup {r : ℝ |
                ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
              extendedIndicator
                (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                  (∑ j, y j * b i j) ≤ β i})
                x := by
  exact empty_transformedEpigraph_implies_representation
    (n := n) (f := f) hEmpty

/-- any represented function satisfies the theorem's
pointwise non-`⊥` side condition. -/
private lemma representation_implies_pointwise_nonbot_sideCondition
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hrepr :
      ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        k ≤ m ∧
          f =
            (fun x =>
              ((sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧
                    r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                extendedIndicator
                  (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                    (∑ j, y j * b i j) ≤ β i})
                  x)) :
    ∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal) := by
  exact representable_pointwise_ne_bot
    (n := n) (f := f) hrepr

/-- membership in a transformed-image subset of Euclidean
space can be transported to function coordinates via `WithLp.toLp`. -/
private lemma mem_transformedImage_coordEuclid_transport
    {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin (n + 1)))} {z : Fin (n + 1) → ℝ} :
    (WithLp.toLp 2 z ∈ S) ↔ z ∈ (WithLp.toLp 2) ⁻¹' S := by
  rfl

/-- unpacking `prodLinearEquiv_append_coord` equals unpacking
`prodLinearEquiv_append` after the coordinate-to-Euclidean coercion. -/
private lemma prodLinearEquivAppendCoord_symm_eq
    {n : ℕ} (z : Fin (n + 1) → ℝ) :
    (prodLinearEquiv_append_coord (n := n)).symm z =
      (prodLinearEquiv_append (n := n)).symm (WithLp.toLp 2 z) := by
  rfl

/-- the packed-coordinate embedding recovers each base
coordinate at `Fin.castSucc`. -/
private lemma prodLinearEquivAppendCoord_castSucc
    {n : ℕ} (x0 : Fin n → ℝ) (μ0 : ℝ) (j0 : Fin n) :
    x0 j0 = (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (Fin.castSucc j0) := by
  rw [prodLinearEquiv_append_coord_apply]
  change x0 j0 = Fin.append x0 (fun _ : Fin 1 => μ0) (Fin.castAdd 1 j0)
  simp

/-- the last packed coordinate equals the appended scalar. -/
private lemma prodLinearEquivAppendCoord_last
    {n : ℕ} (x0 : Fin n → ℝ) (μ0 : ℝ) :
    μ0 = (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (Fin.last n) := by
  rw [prodLinearEquiv_append_coord_apply]
  have hlast : Fin.natAdd n (0 : Fin 1) = Fin.last n := by
    simpa using (Fin.natAdd_last (n := n) (m := 0))
  rw [← hlast]
  change μ0 = Fin.append x0 (fun _ : Fin 1 => μ0) (Fin.natAdd n 0)
  simp

/-- dot product in packed coordinates splits as base
dot product plus product of the appended scalar coordinates. -/
private lemma dotProduct_prodLinearEquivAppendCoord
    {n : ℕ} (p q : (Fin n → ℝ) × ℝ) :
    dotProduct
      (prodLinearEquiv_append_coord (n := n) p)
      (prodLinearEquiv_append_coord (n := n) q) =
      dotProduct p.1 q.1 + p.2 * q.2 := by
  obtain ⟨x, μ⟩ := p
  obtain ⟨y, ν⟩ := q
  rw [prodLinearEquiv_append_coord_apply, prodLinearEquiv_append_coord_apply]
  change dotProduct (Fin.append x (fun _ : Fin 1 => μ)) (Fin.append y (fun _ : Fin 1 => ν)) = _
  rw [dotProduct_finAppend]
  simp [dotProduct]

/-- dot products against packed normals `(b_i, -1)` decode to
the affine expression `dotProduct (b_i) x - μ` at pulled-back coordinates. -/
private lemma dotPacked_point
    {n m : ℕ} {b : Fin m → Fin n → ℝ} (i : Fin m)
    (y : Fin (n + 1) → ℝ) :
    dotProduct y (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) =
      dotProduct (b i) ((prodLinearEquiv_append_coord (n := n)).symm y).1 -
        ((prodLinearEquiv_append_coord (n := n)).symm y).2 := by
  let q : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm y
  have hy : prodLinearEquiv_append_coord (n := n) q = y := by
    simp [q]
  calc
    dotProduct y (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ)))
        = dotProduct (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) y := by
            simp [dotProduct_comm]
    _ = dotProduct
          (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ)))
          (prodLinearEquiv_append_coord (n := n) q) := by
            simp [hy]
    _ = dotProduct (b i) q.1 + (-1 : ℝ) * q.2 := by
          simpa using
            dotProduct_prodLinearEquivAppendCoord
              (n := n) (p := (b i, (-1 : ℝ))) (q := q)
    _ = dotProduct (b i) q.1 - q.2 := by
          ring
    _ = dotProduct (b i) ((prodLinearEquiv_append_coord (n := n)).symm y).1 -
          ((prodLinearEquiv_append_coord (n := n)).symm y).2 := by
            simp [q]

/-- dot products against packed normals `(b_i, 0)` decode to
`dotProduct (b_i) x` at pulled-back coordinates. -/
private lemma dotPacked_direction
    {n m : ℕ} {b : Fin m → Fin n → ℝ} (i : Fin m)
    (y : Fin (n + 1) → ℝ) :
    dotProduct y (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) =
      dotProduct (b i) ((prodLinearEquiv_append_coord (n := n)).symm y).1 := by
  let q : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm y
  have hy : prodLinearEquiv_append_coord (n := n) q = y := by
    simp [q]
  calc
    dotProduct y (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ)))
        = dotProduct (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) y := by
            simp [dotProduct_comm]
    _ = dotProduct
          (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ)))
          (prodLinearEquiv_append_coord (n := n) q) := by
            simp [hy]
    _ = dotProduct (b i) q.1 + (0 : ℝ) * q.2 := by
          simpa using
            dotProduct_prodLinearEquivAppendCoord
              (n := n) (p := (b i, (0 : ℝ))) (q := q)
    _ = dotProduct (b i) q.1 := by
          ring
    _ = dotProduct (b i) ((prodLinearEquiv_append_coord (n := n)).symm y).1 := by
          simp [q]

/-- the transformed-epigraph image is upward closed in the
last coordinate at fixed base point. -/
private lemma transformedEpigraphImage_upwardClosed_lastCoord
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    {x : Fin n → ℝ} {μ t : ℝ}
    (hy :
      prodLinearEquiv_append (n := n) (x, μ) ∈
        ((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f))
    (ht : 0 ≤ t) :
    prodLinearEquiv_append (n := n) (x, μ + t) ∈
      ((fun p => prodLinearEquiv_append (n := n) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
  rcases hy with ⟨p, hpEpi, hpMap⟩
  have hpEq : p = (x, μ) :=
    (prodLinearEquiv_append (n := n)).injective hpMap
  rcases p with ⟨x0, μ0⟩
  cases hpEq
  have hleμ : f x ≤ ((μ : ℝ) : EReal) :=
    (mem_epigraph_univ_iff (f := f)).1 hpEpi
  have hμ_le_μt : ((μ : ℝ) : EReal) ≤ (((μ + t : ℝ) : ℝ) : EReal) := by
    exact_mod_cast (show μ ≤ μ + t from by linarith [ht])
  have hleμt : f x ≤ (((μ + t : ℝ) : ℝ) : EReal) :=
    le_trans hleμ hμ_le_μt
  have hEpi' : (x, μ + t) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f :=
    (mem_epigraph_univ_iff (f := f)).2 hleμt
  exact ⟨(x, μ + t), hEpi', rfl⟩

/-- nonemptiness of the transformed-epigraph image yields a
base point and scalar with finite-epigraph inequality data. -/
private lemma nonempty_transformedEpigraphImage_unpack
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hNonempty :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)).Nonempty) :
    ∃ x : Fin n → ℝ, ∃ μ : ℝ, f x ≤ (μ : EReal) := by
  rcases hNonempty with ⟨y, hy⟩
  rcases hy with ⟨p, hpEpi, hpMap⟩
  rcases p with ⟨x, μ⟩
  refine ⟨x, μ, ?_⟩
  exact (mem_epigraph_univ_iff (f := f)).1 hpEpi

/-- transformed-epigraph image membership at a packed point
is equivalent to ordinary epigraph membership at the unpacked point. -/
private lemma mem_transformedEpigraphImage_iff_mem_epigraph_univ
    {n : ℕ} {f : (Fin n → ℝ) → EReal} {x : Fin n → ℝ} {μ : ℝ} :
    (prodLinearEquiv_append (n := n) (x, μ)) ∈
      ((fun p => prodLinearEquiv_append (n := n) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) ↔
      (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f := by
  constructor
  · intro hmem
    rcases hmem with ⟨p, hpEpi, hpImage⟩
    have hp : p = (x, μ) :=
      (prodLinearEquiv_append (n := n)).injective hpImage
    simpa [hp] using hpEpi
  · intro hmem
    exact ⟨(x, μ), hmem, rfl⟩

/-- polyhedrality of the transformed epigraph image yields a
finite raw halfspace presentation. -/
private lemma nonempty_polyhedral_transformedImage_extract_rawHalfspaces
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hpoly : IsPolyhedralConvexFunction n f) :
    ∃ (m : ℕ) (a : Fin m → Fin (n + 1) → ℝ) (α : Fin m → ℝ),
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        ⋂ i, dotSublevel (n + 1) (a i) (α i) := by
  exact
    (isPolyhedralConvexSet_iff_exists_finite_halfspaces
      (n := n + 1)
      (C :=
        (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)))).1
      hpoly.2

/-- in the `k = 0` branch, feasibility of the domain-inequality
family yields a witness that the split-halfspace set is nonempty. -/
private lemma kZero_splitHalfspaces_allow_negativeLastCoord
    {n m : ℕ} (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ)
    (hfeas : ∃ x0 : Fin n → ℝ, ∀ i : Fin m, (∑ j, x0 j * b i j) ≤ β i) :
    let g : (Fin n → ℝ) → EReal :=
      fun x =>
        ((sSup {r : ℝ |
            ∃ i : Fin m, (i : ℕ) < 0 ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
          extendedIndicator
            (C := {y | ∀ i : Fin m, 0 ≤ (i : ℕ) →
              (∑ j, y j * b i j) ≤ β i})
            x
    let _Simg : Set (Fin (n + 1) → ℝ) :=
      ((fun p => prodLinearEquiv_append (n := n) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) g)
    let Ssplit : Set (Fin (n + 1) → ℝ) :=
      ({z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, (i : ℕ) < 0 →
            dotProduct z (Fin.cases (-1 : ℝ) (b i)) ≤ β i} ∩
        {z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, 0 ≤ (i : ℕ) →
            dotProduct z (Fin.cases (0 : ℝ) (b i)) ≤ β i})
    ∃ y0 : Fin (n + 1) → ℝ, y0 ∈ Ssplit := by
  rcases hfeas with ⟨x0, hx0feas⟩
  let Ssplit : Set (Fin (n + 1) → ℝ) :=
    ({z : Fin (n + 1) → ℝ |
        ∀ i : Fin m, (i : ℕ) < 0 →
          dotProduct z (Fin.cases (-1 : ℝ) (b i)) ≤ β i} ∩
      {z : Fin (n + 1) → ℝ |
        ∀ i : Fin m, 0 ≤ (i : ℕ) →
          dotProduct z (Fin.cases (0 : ℝ) (b i)) ≤ β i})
  change ∃ y0 : Fin (n + 1) → ℝ, y0 ∈ Ssplit
  let y0 : Fin (n + 1) → ℝ := Fin.cases (0 : ℝ) x0
  refine ⟨y0, ?_⟩
  refine And.intro ?_ ?_
  · intro i hi
    exact (Nat.not_lt_zero (i : ℕ) hi).elim
  · intro i hi
    have hdot : dotProduct y0 (Fin.cases (0 : ℝ) (b i)) = dotProduct x0 (b i) := by
      simp [dotProduct, y0, Fin.sum_univ_succ]
    have hfeasDot : dotProduct x0 (b i) ≤ β i := by
      simpa [dotProduct] using hx0feas i
    simpa [hdot] using hfeasDot

/-- equality of transformed-epigraph images determines the
underlying `EReal`-valued function uniquely. -/
private lemma transformedImage_eq_implies_function_eq
    {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hImageEq :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f)) =
        (((fun p => prodLinearEquiv_append (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) g))) :
    f = g := by
  funext x
  have hUpperCutsEq :
      ∀ μ : ℝ, f x ≤ (μ : EReal) ↔ g x ≤ (μ : EReal) := by
    intro μ
    constructor
    · intro hfx
      have hmemF :
          (prodLinearEquiv_append (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) f)) := by
        exact
          (mem_transformedEpigraphImage_iff_mem_epigraph_univ
            (n := n) (f := f) (x := x) (μ := μ)).2
            ((mem_epigraph_univ_iff (f := f)).2 hfx)
      have hmemG :
          (prodLinearEquiv_append (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) g)) := by
        simpa [hImageEq] using hmemF
      exact
        (mem_epigraph_univ_iff (f := g)).1
          ((mem_transformedEpigraphImage_iff_mem_epigraph_univ
            (n := n) (f := g) (x := x) (μ := μ)).1 hmemG)
    · intro hgx
      have hmemG :
          (prodLinearEquiv_append (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) g)) := by
        exact
          (mem_transformedEpigraphImage_iff_mem_epigraph_univ
            (n := n) (f := g) (x := x) (μ := μ)).2
            ((mem_epigraph_univ_iff (f := g)).2 hgx)
      have hmemF :
          (prodLinearEquiv_append (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) f)) := by
        simpa [hImageEq] using hmemG
      exact
        (mem_epigraph_univ_iff (f := f)).1
          ((mem_transformedEpigraphImage_iff_mem_epigraph_univ
            (n := n) (f := f) (x := x) (μ := μ)).1 hmemF)
  apply le_antisymm
  · exact
      (EReal.le_of_forall_lt_iff_le).1
        (by
          intro μ hμ
          exact (hUpperCutsEq μ).2 (le_of_lt hμ))
  · exact
      (EReal.le_of_forall_lt_iff_le).1
        (by
          intro μ hμ
          exact (hUpperCutsEq μ).1 (le_of_lt hμ))

/-- equality of packed-coordinate transformed-epigraph
images determines the underlying `EReal`-valued function uniquely. -/
lemma transformedImageCoord_eq_implies_function_eq
    {n : ℕ} {f g : (Fin n → ℝ) → EReal}
    (hImageEq :
      (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) g) : Set (Fin (n + 1) → ℝ))) :
    f = g := by
  funext x
  have hUpperCutsEq :
      ∀ μ : ℝ, f x ≤ (μ : EReal) ↔ g x ≤ (μ : EReal) := by
    intro μ
    constructor
    · intro hfx
      have hmemF :
          (prodLinearEquiv_append_coord (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) := by
        simpa [prodLinearEquiv_append_coord] using
          (mem_transformedEpigraphImage_iff_mem_epigraph_univ
            (n := n) (f := f) (x := x) (μ := μ)).2
            ((mem_epigraph_univ_iff (f := f)).2 hfx)
      have hmemG :
          (prodLinearEquiv_append_coord (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) g) : Set (Fin (n + 1) → ℝ)) := by
        simpa [hImageEq] using hmemF
      have hmemGEuclid :
          (prodLinearEquiv_append (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) g)) := by
        simpa [prodLinearEquiv_append_coord] using hmemG
      exact
        (mem_epigraph_univ_iff (f := g)).1
          ((mem_transformedEpigraphImage_iff_mem_epigraph_univ
            (n := n) (f := g) (x := x) (μ := μ)).1 hmemGEuclid)
    · intro hgx
      have hmemG :
          (prodLinearEquiv_append_coord (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) g) : Set (Fin (n + 1) → ℝ)) := by
        simpa [prodLinearEquiv_append_coord] using
          (mem_transformedEpigraphImage_iff_mem_epigraph_univ
            (n := n) (f := g) (x := x) (μ := μ)).2
            ((mem_epigraph_univ_iff (f := g)).2 hgx)
      have hmemF :
          (prodLinearEquiv_append_coord (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) := by
        simpa [hImageEq] using hmemG
      have hmemFEuclid :
          (prodLinearEquiv_append (n := n) (x, μ)) ∈
            (((fun p => prodLinearEquiv_append (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) f)) := by
        simpa [prodLinearEquiv_append_coord] using hmemF
      exact
        (mem_epigraph_univ_iff (f := f)).1
          ((mem_transformedEpigraphImage_iff_mem_epigraph_univ
            (n := n) (f := f) (x := x) (μ := μ)).1 hmemFEuclid)
  apply le_antisymm
  · exact
      (EReal.le_of_forall_lt_iff_le).1
        (by
          intro μ hμ
          exact (hUpperCutsEq μ).2 (le_of_lt hμ))
  · exact
      (EReal.le_of_forall_lt_iff_le).1
        (by
          intro μ hμ
          exact (hUpperCutsEq μ).1 (le_of_lt hμ))

/-- the lower-bound guard on the unpacked scalar coordinate
is a polyhedral halfspace in packed coordinates. -/
private lemma lastCoordGuard_polyhedral
    {n : ℕ} :
    IsPolyhedralConvexSet (n + 1)
      {z : Fin (n + 1) → ℝ |
        0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2} := by
  classical
  let b : Fin 1 → Fin (n + 1) → ℝ :=
    fun _ =>
      prodLinearEquiv_append_coord (n := n)
        ((fun _ : Fin n => (0 : ℝ)), (-1 : ℝ))
  let β : Fin 1 → ℝ := fun _ => 0
  refine ⟨Fin 1, inferInstance, b, β, ?_⟩
  ext z
  constructor
  · intro hz
    refine Set.mem_iInter.2 ?_
    intro i
    have hdot :
        dotProduct z (b i) =
          -((prodLinearEquiv_append_coord (n := n)).symm z).2 := by
      have hdotRaw :=
        dotPacked_point
          (n := n) (m := 1)
          (b := fun _ : Fin 1 => (fun _ : Fin n => (0 : ℝ)))
          i z
      simpa [b, dotProduct] using hdotRaw
    have hle : dotProduct z (b i) ≤ β i := by
      have hneg : -((prodLinearEquiv_append_coord (n := n)).symm z).2 ≤ 0 :=
        neg_nonpos.mpr hz
      simpa [β, hdot] using hneg
    simpa [Set.mem_ofPred_eq, b, β] using hle
  · intro hz
    have hz0 : z ∈ dotSublevel (n + 1) (b 0) (β 0) :=
      Set.mem_iInter.1 hz 0
    have hdot :
        dotProduct z (b 0) =
          -((prodLinearEquiv_append_coord (n := n)).symm z).2 := by
      have hdotRaw :=
        dotPacked_point
          (n := n) (m := 1)
          (b := fun _ : Fin 1 => (fun _ : Fin n => (0 : ℝ)))
          0 z
      simpa [b, dotProduct] using hdotRaw
    have hle : -((prodLinearEquiv_append_coord (n := n)).symm z).2 ≤ 0 := by
      simpa [Set.mem_ofPred_eq, b, β, hdot] using hz0
    exact neg_nonpos.mp hle

/-- the guarded packed-normal constraint form is polyhedral. -/
private lemma guardedSplitConstraintSet_polyhedral
    {n k m : ℕ} (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ) :
    IsPolyhedralConvexSet (n + 1)
      (({z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, (i : ℕ) < k →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
        {z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, k ≤ (i : ℕ) →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) ∩
        (if k = 0 then
          {z : Fin (n + 1) → ℝ |
            0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
        else Set.univ)) := by
  have hactive :
      IsPolyhedralConvexSet (n + 1)
        {z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, (i : ℕ) < k →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} := by
    classical
    let ι : Type := {i : Fin m // (i : ℕ) < k}
    let a : ι → Fin (n + 1) → ℝ :=
      fun i => prodLinearEquiv_append_coord (n := n) (b i.1, (-1 : ℝ))
    let α : ι → ℝ := fun i => β i.1
    refine ⟨ι, inferInstance, a, α, ?_⟩
    ext z
    constructor
    · intro hz
      refine Set.mem_iInter.2 ?_
      intro i
      have hz_i : dotProduct z
          (prodLinearEquiv_append_coord (n := n) (b i.1, (-1 : ℝ))) ≤ β i.1 :=
        hz i.1 i.2
      simpa [Set.mem_ofPred_eq, a, α] using hz_i
    · intro hz i hi
      have hz_i : z ∈ dotSublevel (n + 1) (a ⟨i, hi⟩) (α ⟨i, hi⟩) :=
        Set.mem_iInter.1 hz ⟨i, hi⟩
      simpa [Set.mem_ofPred_eq, a, α] using hz_i
  have hdomain :
      IsPolyhedralConvexSet (n + 1)
        {z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, k ≤ (i : ℕ) →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i} := by
    classical
    let ι : Type := {i : Fin m // k ≤ (i : ℕ)}
    let a : ι → Fin (n + 1) → ℝ :=
      fun i => prodLinearEquiv_append_coord (n := n) (b i.1, (0 : ℝ))
    let α : ι → ℝ := fun i => β i.1
    refine ⟨ι, inferInstance, a, α, ?_⟩
    ext z
    constructor
    · intro hz
      refine Set.mem_iInter.2 ?_
      intro i
      have hz_i : dotProduct z
          (prodLinearEquiv_append_coord (n := n) (b i.1, (0 : ℝ))) ≤ β i.1 :=
        hz i.1 i.2
      simpa [Set.mem_ofPred_eq, a, α] using hz_i
    · intro hz i hi
      have hz_i : z ∈ dotSublevel (n + 1) (a ⟨i, hi⟩) (α ⟨i, hi⟩) :=
        Set.mem_iInter.1 hz ⟨i, hi⟩
      simpa [Set.mem_ofPred_eq, a, α] using hz_i
  have hsplit :
      IsPolyhedralConvexSet (n + 1)
        ({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, (i : ℕ) < k →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, k ≤ (i : ℕ) →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) :=
    coordinatePolyhedral_inter hactive hdomain
  by_cases hk0 : k = 0
  · have hguard :
      IsPolyhedralConvexSet (n + 1)
        {z : Fin (n + 1) → ℝ |
          0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2} :=
      lastCoordGuard_polyhedral (n := n)
    have hinter :
        IsPolyhedralConvexSet (n + 1)
          (({z : Fin (n + 1) → ℝ |
              ∀ i : Fin m, (i : ℕ) < k →
                dotProduct z
                  (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
            {z : Fin (n + 1) → ℝ |
              ∀ i : Fin m, k ≤ (i : ℕ) →
                dotProduct z
                  (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) ∩
            {z : Fin (n + 1) → ℝ |
              0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}) :=
      coordinatePolyhedral_inter hsplit hguard
    simpa [hk0] using hinter
  · simpa [hk0, Set.inter_univ] using hsplit

/-- packed normals with last coordinate `-1` decode to
the split affine expression after unpacking coordinates. -/
private lemma dotPacked_point_finCases_normalForm
    {n m : ℕ} {b : Fin m → Fin n → ℝ} (i : Fin m)
    (y : Fin (n + 1) → ℝ) :
    dotProduct y (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) =
      dotProduct (b i) ((prodLinearEquiv_append_coord (n := n)).symm y).1 -
        ((prodLinearEquiv_append_coord (n := n)).symm y).2 := by
  simpa using dotPacked_point (n := n) (m := m) (b := b) i y

/-- packed-direction normals with last coordinate `0` decode
to the base-coordinate dot product after unpacking. -/
private lemma dotPacked_direction_finCases_normalForm
    {n m : ℕ} {b : Fin m → Fin n → ℝ} (i : Fin m)
    (y : Fin (n + 1) → ℝ) :
    dotProduct y (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) =
      dotProduct (b i) ((prodLinearEquiv_append_coord (n := n)).symm y).1 := by
  simpa using dotPacked_direction (n := n) (m := m) (b := b) i y

/-- evaluating the packed normal `(b_i, -1)` at base
coordinates recovers the coefficient function `b_i`. -/
private lemma packedNormal_point_eq_finCases
    {n m : ℕ} {b : Fin m → Fin n → ℝ} (i : Fin m) (j : Fin n) :
    (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) (Fin.castSucc j) = b i j := by
  exact
    (prodLinearEquivAppendCoord_castSucc
      (n := n) (x0 := b i) (μ0 := (-1 : ℝ)) (j0 := j)).symm

/-- evaluating the packed normal `(b_i, 0)` at base
coordinates recovers the coefficient function `b_i`. -/
private lemma packedNormal_direction_eq_finCases
    {n m : ℕ} {b : Fin m → Fin n → ℝ} (i : Fin m) (j : Fin n) :
    (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) (Fin.castSucc j) = b i j := by
  exact
    (prodLinearEquivAppendCoord_castSucc
      (n := n) (x0 := b i) (μ0 := (0 : ℝ)) (j0 := j)).symm

/-- an epigraph upper bound on the represented value at `x`
forces `x` to satisfy all domain-side inequalities. -/
private lemma representation_le_implies_domain_membership
    {n k m : ℕ} {b : Fin m → Fin n → ℝ} {β : Fin m → ℝ}
    {x : Fin n → ℝ} {μ : ℝ}
    (hgμ :
      ((sSup {r : ℝ |
          ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
        extendedIndicator
          (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i})
          x ≤ (μ : EReal)) :
    x ∈ ({y | ∀ i : Fin m, k ≤ (i : ℕ) → (∑ j, y j * b i j) ≤ β i} : Set (Fin n → ℝ)) := by
  by_contra hxC
  have htop : (⊤ : EReal) ≤ (μ : EReal) := by
    simp [ hxC] at hgμ
  exact (not_top_le_coe μ) htop

/-- the same represented upper bound yields an upper bound on
the corresponding affine supremum term. -/
private lemma representation_le_implies_sup_bound
    {n k m : ℕ} {b : Fin m → Fin n → ℝ} {β : Fin m → ℝ}
    {x : Fin n → ℝ} {μ : ℝ}
    (hgμ :
      ((sSup {r : ℝ |
          ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
        extendedIndicator
          (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i})
          x ≤ (μ : EReal)) :
    sSup {r : ℝ | ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} ≤ μ := by
  have hxC :
      x ∈ ({y | ∀ i : Fin m, k ≤ (i : ℕ) → (∑ j, y j * b i j) ≤ β i} : Set (Fin n → ℝ)) :=
    representation_le_implies_domain_membership
      (n := n) (k := k) (m := m) (b := b) (β := β) (x := x) (μ := μ) hgμ
  have hsSup_leE :
      ((sSup {r : ℝ | ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) ≤
        (μ : EReal) := by
    simpa [ hxC] using hgμ
  exact_mod_cast hsSup_leE

/-- each active affine piece (`i < k`) is bounded above by
`μ` whenever the represented value at `x` is bounded by `μ`. -/
private lemma representation_le_implies_active_affine_bound
    {n k m : ℕ} {b : Fin m → Fin n → ℝ} {β : Fin m → ℝ}
    {x : Fin n → ℝ} {μ : ℝ}
    (hgμ :
      ((sSup {r : ℝ |
          ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
        extendedIndicator
          (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i})
          x ≤ (μ : EReal))
    (i : Fin m) (hi : (i : ℕ) < k) :
    (∑ j, x j * b i j) - β i ≤ μ := by
  let A : Set ℝ :=
    {r : ℝ | ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i}
  have hsSup_le : sSup A ≤ μ := by
    simpa [A] using
      representation_le_implies_sup_bound
        (n := n) (k := k) (m := m) (b := b) (β := β) (x := x) (μ := μ) hgμ
  have hA_sub : A ⊆ Set.range (fun i : Fin m => (∑ j, x j * b i j) - β i) := by
    intro r hr
    rcases hr with ⟨i', _hi', rfl⟩
    exact ⟨i', rfl⟩
  have hA_finite : Set.Finite A :=
    (Set.finite_range (fun i : Fin m => (∑ j, x j * b i j) - β i)).subset hA_sub
  have hA_bdd : BddAbove A := hA_finite.bddAbove
  have hi_memA : (∑ j, x j * b i j) - β i ∈ A := by
    exact ⟨i, hi, rfl⟩
  exact le_trans (le_csSup hA_bdd hi_memA) hsSup_le

/-- dot products against the `Fin.cases` split normals
expand into the zero-coordinate term plus the `succ`-indexed base sum. -/
private lemma dotFinCasesNormals_unpacked_normalForm
    {n m : ℕ} {b : Fin m → Fin n → ℝ} (i : Fin m)
    (z : Fin (n + 1) → ℝ) :
    dotProduct z (Fin.cases (-1 : ℝ) (b i)) =
      z 0 * (-1 : ℝ) + ∑ j : Fin n, z j.succ * b i j ∧
    dotProduct z (Fin.cases (0 : ℝ) (b i)) =
      ∑ j : Fin n, z j.succ * b i j := by
  constructor
  ·
    calc
      dotProduct z (Fin.cases (-1 : ℝ) (b i))
          = ∑ t : Fin (n + 1), z t * Fin.cases (-1 : ℝ) (b i) t := by
              simp [dotProduct]
      _ = z 0 * (-1 : ℝ) + ∑ j : Fin n, z j.succ * Fin.cases (-1 : ℝ) (b i) j.succ := by
            simp [Fin.sum_univ_succ]
      _ = z 0 * (-1 : ℝ) + ∑ j : Fin n, z j.succ * b i j := by
            simp [Fin.cases_succ]
  ·
    calc
      dotProduct z (Fin.cases (0 : ℝ) (b i))
          = ∑ t : Fin (n + 1), z t * Fin.cases (0 : ℝ) (b i) t := by
              simp [dotProduct]
      _ = z 0 * (0 : ℝ) + ∑ j : Fin n, z j.succ * Fin.cases (0 : ℝ) (b i) j.succ := by
            simp [Fin.sum_univ_succ]
      _ = ∑ j : Fin n, z j.succ * b i j := by
            simp [Fin.cases_succ]

/-- for `n = 1`, `k = m = 1`, and zero coefficients,
the packed point corresponding to `(x, μ) = (-1, 0)` belongs to the transformed
epigraph image of the represented function. -/
private lemma counterexample_mem_transformedImage
    :
    let g : (Fin 1 → ℝ) → EReal :=
      fun x =>
        ((sSup {r : ℝ |
            ∃ i : Fin 1, (i : ℕ) < 1 ∧ r = (∑ j, x j * (0 : ℝ)) - (0 : ℝ)} : ℝ) : EReal) +
          extendedIndicator
            (C := {y : Fin 1 → ℝ | ∀ i : Fin 1, 1 ≤ (i : ℕ) →
              (∑ j, y j * (0 : ℝ)) ≤ (0 : ℝ)})
            x
    let z0 : Fin 2 → ℝ :=
      prodLinearEquiv_append (n := 1) ((fun _ : Fin 1 => (-1 : ℝ)), (0 : ℝ))
    z0 ∈ (((fun p => prodLinearEquiv_append (n := 1) p) ''
      epigraph (Set.univ : Set (Fin 1 → ℝ)) g) : Set (Fin 2 → ℝ)) := by
  intro g z0
  have hmemEpi :
      ((fun _ : Fin 1 => (-1 : ℝ)), (0 : ℝ)) ∈
        epigraph (Set.univ : Set (Fin 1 → ℝ)) g := by
    exact (mem_epigraph_univ_iff (f := g)).2 (by simp [g])
  refine ⟨((fun _ : Fin 1 => (-1 : ℝ)), (0 : ℝ)), ?_, rfl⟩
  exact hmemEpi

/-- under the same concrete data, the point above violates
the split `Fin.cases` affine-constraint family. -/
private lemma counterexample_not_mem_finCases_split
    :
    let z0 : Fin 2 → ℝ :=
      prodLinearEquiv_append (n := 1) ((fun _ : Fin 1 => (-1 : ℝ)), (0 : ℝ))
    z0 ∉
      ({z : Fin 2 → ℝ |
          ∀ i : Fin 1, (i : ℕ) < 1 →
            dotProduct z (Fin.cases (-1 : ℝ) (fun _ : Fin 1 => (0 : ℝ))) ≤ (0 : ℝ)} ∩
        {z : Fin 2 → ℝ |
          ∀ i : Fin 1, 1 ≤ (i : ℕ) →
            dotProduct z (Fin.cases (0 : ℝ) (fun _ : Fin 1 => (0 : ℝ))) ≤ (0 : ℝ)}) := by
  intro z0 hz
  have hlt : (((0 : Fin 1) : Fin 1) : ℕ) < 1 := by simp
  have hineq :
      dotProduct z0 (Fin.cases (-1 : ℝ) (fun _ : Fin 1 => (0 : ℝ))) ≤ (0 : ℝ) :=
    hz.1 0 hlt
  have hdot :
      dotProduct z0 (Fin.cases (-1 : ℝ) (fun _ : Fin 1 => (0 : ℝ))) = (1 : ℝ) := by
    have h0 : z0 0 = (-1 : ℝ) := by
      simpa [z0, prodLinearEquiv_append_coord] using
        (prodLinearEquivAppendCoord_castSucc
          (n := 1) (x0 := fun _ : Fin 1 => (-1 : ℝ)) (μ0 := (0 : ℝ)) (j0 := (0 : Fin 1))).symm
    calc
      dotProduct z0 (Fin.cases (-1 : ℝ) (fun _ : Fin 1 => (0 : ℝ)))
          = z0 0 * (-1 : ℝ) + ∑ j : Fin 1, z0 j.succ * (0 : ℝ) := by
              simpa using
                (dotFinCasesNormals_unpacked_normalForm
                  (n := 1) (m := 1) (b := fun _ : Fin 1 => (fun _ : Fin 1 => (0 : ℝ)))
                  (i := (0 : Fin 1)) z0).1
      _ = (1 : ℝ) := by simp [h0]
  linarith [hineq, hdot]

/-- the concrete one-dimensional witness separates the
transformed epigraph image from the split `Fin.cases` constraints. -/
private lemma counterexample_transformedImage_ne_finCases_split
    :
    let g : (Fin 1 → ℝ) → EReal :=
      fun x =>
        ((sSup {r : ℝ |
            ∃ i : Fin 1, (i : ℕ) < 1 ∧ r = (∑ j, x j * (0 : ℝ)) - (0 : ℝ)} : ℝ) : EReal) +
          extendedIndicator
            (C := {y : Fin 1 → ℝ | ∀ i : Fin 1, 1 ≤ (i : ℕ) →
              (∑ j, y j * (0 : ℝ)) ≤ (0 : ℝ)})
            x
    let Simg : Set (Fin 2 → ℝ) :=
      ((fun p => prodLinearEquiv_append (n := 1) p) ''
        epigraph (Set.univ : Set (Fin 1 → ℝ)) g)
    let Ssplit : Set (Fin 2 → ℝ) :=
      ({z : Fin 2 → ℝ |
          ∀ i : Fin 1, (i : ℕ) < 1 →
            dotProduct z (Fin.cases (-1 : ℝ) (fun _ : Fin 1 => (0 : ℝ))) ≤ (0 : ℝ)} ∩
        {z : Fin 2 → ℝ |
          ∀ i : Fin 1, 1 ≤ (i : ℕ) →
            dotProduct z (Fin.cases (0 : ℝ) (fun _ : Fin 1 => (0 : ℝ))) ≤ (0 : ℝ)})
    Simg ≠ Ssplit := by
  intro g Simg Ssplit hEq
  let z0 : Fin 2 → ℝ :=
    prodLinearEquiv_append (n := 1) ((fun _ : Fin 1 => (-1 : ℝ)), (0 : ℝ))
  have hzSimg : z0 ∈ Simg := by
    simpa [Simg, z0, g] using counterexample_mem_transformedImage
  have hzSsplit : z0 ∈ Ssplit := by
    simpa [hEq] using hzSimg
  have hzNotSsplit : z0 ∉ Ssplit := by
    simpa [Ssplit, z0] using counterexample_not_mem_finCases_split
  exact hzNotSsplit hzSsplit

/-- a max-affine-plus-indicator representation has transformed
epigraph image equal to packed-normal constraints with the `k = 0` last-coordinate guard. -/
private lemma representation_transformedImage_eq_constraints_with_lastCoord_guard
    {n k m : ℕ} (hk : k ≤ m) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ) :
    let g : (Fin n → ℝ) → EReal :=
      fun x =>
        ((sSup {r : ℝ |
            ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
          extendedIndicator
            (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
              (∑ j, y j * b i j) ≤ β i})
            x
    let Simg : Set (Fin (n + 1) → ℝ) :=
      ((fun p => prodLinearEquiv_append (n := n) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) g)
    let Ssplit : Set (Fin (n + 1) → ℝ) :=
      ({z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, (i : ℕ) < k →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
        {z : Fin (n + 1) → ℝ |
          ∀ i : Fin m, k ≤ (i : ℕ) →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i})
    let Sguard : Set (Fin (n + 1) → ℝ) :=
      {z : Fin (n + 1) → ℝ |
        0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
    Simg = Ssplit ∩ (if k = 0 then Sguard else Set.univ) := by
  intro g Simg Ssplit Sguard
  ext z
  constructor
  · intro hzImg
    let xμ : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm z
    let x : Fin n → ℝ := xμ.1
    let μ : ℝ := xμ.2
    let C : Set (Fin n → ℝ) :=
      {y | ∀ i : Fin m, k ≤ (i : ℕ) → (∑ j, y j * b i j) ≤ β i}
    have hzPackedCoord :
        prodLinearEquiv_append_coord (n := n) (x, μ) = z := by
      change
        prodLinearEquiv_append_coord (n := n)
            ((prodLinearEquiv_append_coord (n := n)).symm z) = z
      simp
    have hzImgCoord :
        z ∈
          ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) g) := by
      exact hzImg
    have hzImgPackedCoord :
        prodLinearEquiv_append_coord (n := n) (x, μ) ∈
          ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) g) := by
      simpa [hzPackedCoord] using hzImgCoord
    have hxμEpi : (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) g := by
      rcases hzImgPackedCoord with ⟨p, hpEpi, hpMap⟩
      have hp : p = (x, μ) :=
        (prodLinearEquiv_append_coord (n := n)).injective hpMap
      simpa [hp] using hpEpi
    have hgμ : g x ≤ (μ : EReal) :=
      (mem_epigraph_univ_iff (f := g)).1 hxμEpi
    have hxC : x ∈ C := by
      exact
        representation_le_implies_domain_membership
          (n := n) (k := k) (m := m) (b := b) (β := β) (x := x) (μ := μ)
          (by simpa [g, C] using hgμ)
    have hzActive :
        ∀ i : Fin m, (i : ℕ) < k →
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i := by
      intro i hi
      have hAffine :
          (∑ j, x j * b i j) - β i ≤ μ := by
        exact
          representation_le_implies_active_affine_bound
            (n := n) (k := k) (m := m) (b := b) (β := β) (x := x) (μ := μ)
            (by simpa [g, C] using hgμ) i hi
      have hdot :
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) =
            (∑ j, x j * b i j) - μ := by
        calc
          dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ)))
              = dotProduct (b i) x - μ := by
                  simpa [x, μ] using
                    (dotPacked_point
                      (n := n) (m := m) (b := b) i z)
          _ = dotProduct x (b i) - μ := by rw [dotProduct_comm]
          _ = (∑ j, x j * b i j) - μ := by simp [dotProduct]
      linarith [hAffine, hdot]
    have hzDomain :
        ∀ i : Fin m, k ≤ (i : ℕ) →
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i := by
      intro i hi
      have hDomainIneq : (∑ j, x j * b i j) ≤ β i := hxC i hi
      have hdot :
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) =
            (∑ j, x j * b i j) := by
        calc
          dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ)))
              = dotProduct (b i) x := by
                  simpa [x] using
                    (dotPacked_direction
                      (n := n) (m := m) (b := b) i z)
          _ = dotProduct x (b i) := by rw [dotProduct_comm]
          _ = (∑ j, x j * b i j) := by simp [dotProduct]
      simpa [hdot] using hDomainIneq
    have hzSplit : z ∈ Ssplit := by
      exact ⟨hzActive, hzDomain⟩
    have hzGuard :
        z ∈ (if k = 0 then Sguard else Set.univ) := by
      by_cases hk0 : k = 0
      · have hsSupLe :
          sSup {r : ℝ |
              ∃ i : Fin m, (i : ℕ) < k ∧
                r = (∑ j, x j * b i j) - β i} ≤ μ := by
          exact
            representation_le_implies_sup_bound
              (n := n) (k := k) (m := m) (b := b) (β := β) (x := x) (μ := μ)
              (by simpa [g, C] using hgμ)
        have hμ_nonneg : 0 ≤ μ := by
          have hsSupZero :
              sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧
                    r = (∑ j, x j * b i j) - β i} = 0 := by
            simp [hk0]
          simpa [hsSupZero] using hsSupLe
        have hzSguard : z ∈ Sguard := by
          simpa [Sguard, x, μ, xμ] using hμ_nonneg
        simpa [hk0] using hzSguard
      · simp [hk0]
    exact ⟨hzSplit, hzGuard⟩
  · intro hz
    have hzSplit : z ∈ Ssplit := hz.1
    have hzGuard : z ∈ (if k = 0 then Sguard else Set.univ) := hz.2
    let xμ : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm z
    let x : Fin n → ℝ := xμ.1
    let μ : ℝ := xμ.2
    let C : Set (Fin n → ℝ) :=
      {y | ∀ i : Fin m, k ≤ (i : ℕ) → (∑ j, y j * b i j) ≤ β i}
    let A : Set ℝ :=
      {r : ℝ | ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i}
    have hzActive :
        ∀ i : Fin m, (i : ℕ) < k →
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i :=
      hzSplit.1
    have hzDomain :
        ∀ i : Fin m, k ≤ (i : ℕ) →
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i :=
      hzSplit.2
    have hxC : x ∈ C := by
      intro i hi
      have hPacked :
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i :=
        hzDomain i hi
      have hdot :
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) =
            (∑ j, x j * b i j) := by
        calc
          dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ)))
              = dotProduct (b i) x := by
                  simpa [x] using
                    (dotPacked_direction
                      (n := n) (m := m) (b := b) i z)
          _ = dotProduct x (b i) := by rw [dotProduct_comm]
          _ = (∑ j, x j * b i j) := by simp [dotProduct]
      simpa [hdot] using hPacked
    have hμ_nonneg_if_k0 : k = 0 → 0 ≤ μ := by
      intro hk0
      have hzSguard : z ∈ Sguard := by
        simpa [hk0] using hzGuard
      simpa [Sguard, μ, xμ] using hzSguard
    have hA_upper : ∀ r ∈ A, r ≤ μ := by
      intro r hr
      rcases hr with ⟨i, hi, rfl⟩
      have hPacked :
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i :=
        hzActive i hi
      have hdot :
          dotProduct z
            (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) =
            (∑ j, x j * b i j) - μ := by
        calc
          dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ)))
              = dotProduct (b i) x - μ := by
                  simpa [x, μ] using
                    (dotPacked_point
                      (n := n) (m := m) (b := b) i z)
          _ = dotProduct x (b i) - μ := by rw [dotProduct_comm]
          _ = (∑ j, x j * b i j) - μ := by simp [dotProduct]
      linarith [hPacked, hdot]
    have hsSup_le : sSup A ≤ μ := by
      by_cases hk0 : k = 0
      · have hμ_nonneg : 0 ≤ μ := hμ_nonneg_if_k0 hk0
        have hAempty : A = ∅ := by
          ext r
          constructor
          · intro hr
            rcases hr with ⟨i, hi, _⟩
            have hi0 : (i : ℕ) < 0 := by simp [hk0] at hi ⊢
            exact (Nat.not_lt_zero (i : ℕ)) hi0
          · intro hr
            exact False.elim (Set.notMem_empty r hr)
        have hsSupZero : sSup A = 0 := by
          simp [hAempty]
        simpa [hsSupZero] using hμ_nonneg
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hmpos : 0 < m := lt_of_lt_of_le hkpos hk
        let i0 : Fin m := ⟨0, hmpos⟩
        have hi0 : (i0 : ℕ) < k := by
          simpa [i0] using hkpos
        have hA_nonempty : A.Nonempty := by
          refine ⟨(∑ j, x j * b i0 j) - β i0, ?_⟩
          exact ⟨i0, hi0, rfl⟩
        exact csSup_le hA_nonempty hA_upper
    have hsSup_le_EReal : ((sSup A : ℝ) : EReal) ≤ (μ : EReal) := by
      exact_mod_cast hsSup_le
    have hIndicator_zero : extendedIndicator (C := C) x = (0 : EReal) := by
      simp [ hxC]
    have hgμ : g x ≤ (μ : EReal) := by
      simpa [g, A, C, hIndicator_zero] using hsSup_le_EReal
    have hxμEpi : (x, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) g :=
      (mem_epigraph_univ_iff (f := g)).2 hgμ
    have hzPackedCoord :
        prodLinearEquiv_append_coord (n := n) (x, μ) = z := by
      change
        prodLinearEquiv_append_coord (n := n)
            ((prodLinearEquiv_append_coord (n := n)).symm z) = z
      simp
    have hzImageCoord :
        prodLinearEquiv_append_coord (n := n) (x, μ) ∈
          ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) g) := by
      exact ⟨(x, μ), hxμEpi, rfl⟩
    have hzImgCoord :
        z ∈
          ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) g) := by
      simpa [hzPackedCoord] using hzImageCoord
    exact hzImgCoord

/-- polyhedrality of the transformed-epigraph image implies
convexity of the represented function on `univ`. -/
private lemma convexFunctionOn_of_polyhedralTransformedEpigraph
    {n : ℕ} {g : (Fin n → ℝ) → EReal}
    (hpoly :
      IsPolyhedralConvexSet (n + 1)
        (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) g) : Set (Fin (n + 1) → ℝ))) :
    ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g := by
  let e := prodLinearEquiv_append_coord (n := n)
  have hpolyCoord :
      IsPolyhedralConvexSet (n + 1)
        ((fun p => e p) '' epigraph (Set.univ : Set (Fin n → ℝ)) g) := by
    exact hpoly
  have hconvImage :
      Convex ℝ ((fun p => e p) '' epigraph (Set.univ : Set (Fin n → ℝ)) g) :=
    coordinatePolyhedral_convex
      (n := n + 1)
      (C := ((fun p => e p) '' epigraph (Set.univ : Set (Fin n → ℝ)) g))
      hpolyCoord
  have hconvPreimage :
      Convex ℝ (((fun p => e p) ⁻¹'
        (((fun p => e p) '' epigraph (Set.univ : Set (Fin n → ℝ)) g)))) := by
    simpa using hconvImage.linear_preimage e.toLinearMap
  have hpreimageEq :
      ((fun p => e p) ⁻¹' (((fun p => e p) '' epigraph (Set.univ : Set (Fin n → ℝ)) g))) =
        epigraph (Set.univ : Set (Fin n → ℝ)) g :=
    Set.preimage_image_eq _ e.injective
  simpa [ConvexFunctionOn, e, hpreimageEq] using hconvPreimage

/-- in a nonempty raw halfspace presentation of the transformed
epigraph image, each raw normal has nonpositive last coordinate. -/
private lemma rawHalfspaces_lastCoord_nonpos
    {n m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin (n + 1) → ℝ} {α : Fin m → ℝ}
    (hRaw :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        ⋂ i, dotSublevel (n + 1) (a i) (α i))
    (hNonempty :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)).Nonempty) :
    ∀ i : Fin m, a i (Fin.last n) ≤ 0 := by
  have hRawCoord :
      (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        ⋂ i, dotSublevel (n + 1) (a i) (α i) := by
    exact hRaw
  have hNonemptyCoord :
      (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)).Nonempty := by
    simpa [prodLinearEquiv_append_coord] using hNonempty
  rcases
    nonempty_transformedEpigraphImage_unpack
      (n := n) (f := f) hNonempty with
    ⟨x0, μ0, hx0μ0⟩
  have hz0 :
      prodLinearEquiv_append_coord (n := n) (x0, μ0) ∈
        (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) := by
    refine ⟨(x0, μ0), ?_, rfl⟩
    exact (mem_epigraph_univ_iff (f := f)).2 hx0μ0
  intro i
  by_contra hnonpos
  have hcpos : 0 < a i (Fin.last n) := lt_of_not_ge hnonpos
  let c : ℝ := a i (Fin.last n)
  let d : ℝ := dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (a i)
  have hz0Inter :
      prodLinearEquiv_append_coord (n := n) (x0, μ0) ∈
        ⋂ j : Fin m, dotSublevel (n + 1) (a j) (α j) := by
    simpa [hRawCoord] using hz0
  have hz0Ineq :
      dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (a i) ≤ α i := by
    have hz0i :
        prodLinearEquiv_append_coord (n := n) (x0, μ0) ∈
          dotSublevel (n + 1) (a i) (α i) :=
      Set.mem_iInter.1 hz0Inter i
    simpa [Set.mem_ofPred_eq] using hz0i
  have hnum_nonneg : 0 ≤ α i - d := by
    have hd_le : d ≤ α i := by
      simpa [d] using hz0Ineq
    linarith
  let t : ℝ := (α i - d) / c + 1
  have hcpos_c : 0 < c := by
    simpa [c] using hcpos
  have ht_nonneg : 0 ≤ t := by
    have hdiv_nonneg : 0 ≤ (α i - d) / c := by
      exact div_nonneg hnum_nonneg (le_of_lt hcpos_c)
    have ht_eq : t = (α i - d) / c + 1 := rfl
    linarith [hdiv_nonneg, ht_eq]
  have hz_t_append :
      prodLinearEquiv_append (n := n) (x0, μ0 + t) ∈
        ((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) :=
    transformedEpigraphImage_upwardClosed_lastCoord
      (n := n) (f := f) (x := x0) (μ := μ0) (t := t)
      (by simpa [prodLinearEquiv_append_coord] using hz0) ht_nonneg
  have hz_t :
      prodLinearEquiv_append_coord (n := n) (x0, μ0 + t) ∈
        ((fun p => prodLinearEquiv_append_coord (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) := by
    simpa [prodLinearEquiv_append_coord] using hz_t_append
  have hz_tInter :
      prodLinearEquiv_append_coord (n := n) (x0, μ0 + t) ∈
        ⋂ j : Fin m, dotSublevel (n + 1) (a j) (α j) := by
    simpa [hRawCoord] using hz_t
  have hz_tIneq :
      dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0 + t)) (a i) ≤ α i := by
    have hz_ti :
        prodLinearEquiv_append_coord (n := n) (x0, μ0 + t) ∈
          dotSublevel (n + 1) (a i) (α i) :=
      Set.mem_iInter.1 hz_tInter i
    simpa [Set.mem_ofPred_eq] using hz_ti
  let q : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm (a i)
  have hdot_t_coord :
      dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0 + t)) (a i) =
        dotProduct x0 q.1 + (μ0 + t) * q.2 := by
    calc
      dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0 + t)) (a i)
          = dotProduct
              (prodLinearEquiv_append_coord (n := n) (x0, μ0 + t))
              (prodLinearEquiv_append_coord (n := n) q) := by
              simp [q]
      _ = dotProduct x0 q.1 + (μ0 + t) * q.2 := by
            simpa [q] using
              dotProduct_prodLinearEquivAppendCoord
                (n := n) (p := (x0, μ0 + t)) (q := q)
  have hdot_0_coord :
      dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (a i) =
        dotProduct x0 q.1 + μ0 * q.2 := by
    calc
      dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (a i)
          = dotProduct
              (prodLinearEquiv_append_coord (n := n) (x0, μ0))
              (prodLinearEquiv_append_coord (n := n) q) := by
              simp [q]
      _ = dotProduct x0 q.1 + μ0 * q.2 := by
            simpa [q] using
              dotProduct_prodLinearEquivAppendCoord
                (n := n) (p := (x0, μ0)) (q := q)
  have hd_eq : d = dotProduct x0 q.1 + μ0 * q.2 := by
    simpa [d, prodLinearEquiv_append_coord] using hdot_0_coord
  have hq2_eq_c : q.2 = c := by
    have hqlast :
        q.2 = (prodLinearEquiv_append_coord (n := n) q) (Fin.last n) := by
      simpa using
        prodLinearEquivAppendCoord_last
          (n := n) (x0 := q.1) (μ0 := q.2)
    have hqa :
        (prodLinearEquiv_append_coord (n := n) q) (Fin.last n) = a i (Fin.last n) := by
      have hqa_all :
          prodLinearEquiv_append_coord (n := n) q = a i := by
        simp [q]
      exact congrArg (fun v : Fin (n + 1) → ℝ => v (Fin.last n)) hqa_all
    calc
      q.2 = (prodLinearEquiv_append_coord (n := n) q) (Fin.last n) := hqlast
      _ = a i (Fin.last n) := hqa
      _ = c := by rfl
  have hdot_t :
      dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0 + t)) (a i) = d + t * c := by
    calc
      dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0 + t)) (a i)
          = dotProduct x0 q.1 + (μ0 + t) * q.2 := by
              exact hdot_t_coord
      _ = (dotProduct x0 q.1 + μ0 * q.2) + t * q.2 := by ring
      _ = d + t * q.2 := by rw [hd_eq]
      _ = d + t * c := by rw [hq2_eq_c]
  have hbound : d + t * c ≤ α i := by
    simpa [hdot_t] using hz_tIneq
  have hc_ne : c ≠ 0 := ne_of_gt hcpos_c
  have ht_mul : t * c = (α i - d) + c := by
    calc
      t * c = (((α i - d) / c + 1) * c) := by
        simp [t]
      _ = (α i - d) + c := by
        field_simp [hc_ne]
  have hstrict : α i < d + t * c := by
    have hEq : d + t * c = α i + c := by
      calc
        d + t * c = d + ((α i - d) + c) := by rw [ht_mul]
        _ = α i + c := by ring
    linarith [hEq, hcpos_c]
  linarith [hbound, hstrict]

/-- from a nonempty transformed epigraph image and the repaired
polyhedral/non-`⊥` hypotheses, reconstruct a max-affine-plus-indicator representation. -/
private lemma nonempty_nonbot_forces_negative_lastCoeff_constraint
    {n m : ℕ} {f : (Fin n → ℝ) → EReal}
    {a : Fin m → Fin (n + 1) → ℝ} {α : Fin m → ℝ}
    (hRaw :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        ⋂ i, dotSublevel (n + 1) (a i) (α i))
    (hNonempty :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)).Nonempty)
    (hnonbot : ∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal)) :
    ∃ i : Fin m, a i (Fin.last n) < 0 := by
  by_contra hNoNeg
  have hLastCoeffNonpos :
      ∀ i : Fin m, a i (Fin.last n) ≤ 0 :=
    rawHalfspaces_lastCoord_nonpos
      (n := n) (m := m) (f := f) (a := a) (α := α) hRaw hNonempty
  have hLastCoeffZero :
      ∀ i : Fin m, a i (Fin.last n) = 0 := by
    intro i
    have hnotlt : ¬ a i (Fin.last n) < 0 := by
      intro hi
      exact hNoNeg ⟨i, hi⟩
    exact le_antisymm (hLastCoeffNonpos i) (le_of_not_gt hnotlt)
  rcases
    nonempty_transformedEpigraphImage_unpack
      (n := n) (f := f) hNonempty with
    ⟨x0, μ0, hx0μ0⟩
  have hRawCoord :
      (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        ⋂ i, dotSublevel (n + 1) (a i) (α i) := by
    exact hRaw
  have hz0Coord :
      prodLinearEquiv_append_coord (n := n) (x0, μ0) ∈
        (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) := by
    refine ⟨(x0, μ0), ?_, rfl⟩
    exact (mem_epigraph_univ_iff (f := f)).2 hx0μ0
  have hz0Inter :
      prodLinearEquiv_append_coord (n := n) (x0, μ0) ∈
        ⋂ i : Fin m, dotSublevel (n + 1) (a i) (α i) := by
    simpa [hRawCoord] using hz0Coord
  have hAllMu : ∀ μ : ℝ, f x0 ≤ (μ : EReal) := by
    intro μ
    have hzμInter :
        prodLinearEquiv_append_coord (n := n) (x0, μ) ∈
          ⋂ i : Fin m, dotSublevel (n + 1) (a i) (α i) := by
      refine Set.mem_iInter.2 ?_
      intro i
      have hz0i :
          prodLinearEquiv_append_coord (n := n) (x0, μ0) ∈
            dotSublevel (n + 1) (a i) (α i) :=
        Set.mem_iInter.1 hz0Inter i
      have hz0ineq :
          dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (a i) ≤ α i := by
        simpa [Set.mem_ofPred_eq] using hz0i
      let q : (Fin n → ℝ) × ℝ := (prodLinearEquiv_append_coord (n := n)).symm (a i)
      have hdotμ :
          dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ)) (a i) =
            dotProduct x0 q.1 + μ * q.2 := by
        calc
          dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ)) (a i)
              = dotProduct
                  (prodLinearEquiv_append_coord (n := n) (x0, μ))
                  (prodLinearEquiv_append_coord (n := n) q) := by
                  simp [q]
          _ = dotProduct x0 q.1 + μ * q.2 := by
                simpa [q] using
                  dotProduct_prodLinearEquivAppendCoord
                    (n := n) (p := (x0, μ)) (q := q)
      have hdotμ0 :
          dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (a i) =
            dotProduct x0 q.1 + μ0 * q.2 := by
        calc
          dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (a i)
              = dotProduct
                  (prodLinearEquiv_append_coord (n := n) (x0, μ0))
                  (prodLinearEquiv_append_coord (n := n) q) := by
                  simp [q]
          _ = dotProduct x0 q.1 + μ0 * q.2 := by
                simpa [q] using
                  dotProduct_prodLinearEquivAppendCoord
                    (n := n) (p := (x0, μ0)) (q := q)
      have hq2_eq0 : q.2 = 0 := by
        have hqlast :
            q.2 = (prodLinearEquiv_append_coord (n := n) q) (Fin.last n) := by
          simpa using
            prodLinearEquivAppendCoord_last
              (n := n) (x0 := q.1) (μ0 := q.2)
        have hqa :
            (prodLinearEquiv_append_coord (n := n) q) (Fin.last n) = a i (Fin.last n) := by
          have hqa_all :
              prodLinearEquiv_append_coord (n := n) q = a i := by
            simp [q]
          exact congrArg (fun v : Fin (n + 1) → ℝ => v (Fin.last n)) hqa_all
        calc
          q.2 = (prodLinearEquiv_append_coord (n := n) q) (Fin.last n) := hqlast
          _ = a i (Fin.last n) := hqa
          _ = 0 := hLastCoeffZero i
      have hdot_eq :
          dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ)) (a i) =
            dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (a i) := by
        calc
          dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ)) (a i)
              = dotProduct x0 q.1 + μ * q.2 := hdotμ
          _ = dotProduct x0 q.1 := by simp [hq2_eq0]
          _ = dotProduct x0 q.1 + μ0 * q.2 := by simp [hq2_eq0]
          _ = dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ0)) (a i) := by
              simpa using hdotμ0.symm
      have hzμineq :
          dotProduct (prodLinearEquiv_append_coord (n := n) (x0, μ)) (a i) ≤ α i := by
        simpa [hdot_eq] using hz0ineq
      simpa [Set.mem_ofPred_eq] using hzμineq
    have hzμCoord :
        prodLinearEquiv_append_coord (n := n) (x0, μ) ∈
          (((fun p => prodLinearEquiv_append_coord (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) := by
      simpa [hRawCoord] using hzμInter
    have hxμEpi : (x0, μ) ∈ epigraph (Set.univ : Set (Fin n → ℝ)) f :=
      (mem_transformedEpigraphImage_iff_mem_epigraph_univ
        (n := n) (f := f) (x := x0) (μ := μ)).1 (by
          simpa [prodLinearEquiv_append_coord] using hzμCoord)
    exact (mem_epigraph_univ_iff (f := f)).1 hxμEpi
  have hfx0Bot : f x0 = (⊥ : EReal) := by
    by_contra hNotBot
    by_cases hTop : f x0 = (⊤ : EReal)
    · have hleTop : (⊤ : EReal) ≤ (0 : EReal) := by
        simpa [hTop] using hAllMu 0
      exact (not_le_of_gt (EReal.coe_lt_top (0 : ℝ))) hleTop
    · have hcoe : (((f x0).toReal : ℝ) : EReal) = f x0 := by
        simpa using (EReal.coe_toReal hTop hNotBot)
      have hleToReal :
          (((f x0).toReal : ℝ) : EReal) ≤ (((f x0).toReal - 1 : ℝ) : EReal) := by
        calc
          (((f x0).toReal : ℝ) : EReal) = f x0 := hcoe
          _ ≤ (((f x0).toReal - 1 : ℝ) : EReal) := hAllMu ((f x0).toReal - 1)
      have hleToRealReal : (f x0).toReal ≤ (f x0).toReal - 1 := by
        exact_mod_cast hleToReal
      linarith
  exact (hnonbot x0) hfx0Bot

/-- under a nonpositive last-coordinate hypothesis,
each raw normal is classified as either strictly negative or exactly zero on the
last coordinate. -/
private lemma lastCoord_nonpos_partition_neg_or_zero
    {n m : ℕ} {a : Fin m → Fin (n + 1) → ℝ}
    (hLastCoeffNonpos : ∀ i : Fin m, a i (Fin.last n) ≤ 0) :
    ∀ i : Fin m, a i (Fin.last n) < 0 ∨ a i (Fin.last n) = 0 := by
  intro i
  exact lt_or_eq_of_le (hLastCoeffNonpos i)

/-- if one raw halfspace has strictly negative last
coefficient, then the subtype of negative-index constraints is nonempty, so its
finite cardinal is nonzero. -/
private lemma negativeIndex_nonempty_implies_k_ne_zero_for_blockData
    {n m : ℕ} {a : Fin m → Fin (n + 1) → ℝ}
    (hHasNegativeLastCoeff : ∃ i : Fin m, a i (Fin.last n) < 0) :
    let Ineg : Type := {i : Fin m // a i (Fin.last n) < 0}
    let k : ℕ := Fintype.card Ineg
    k ≠ 0 := by
  intro Ineg k
  rcases hHasNegativeLastCoeff with ⟨i0, hi0⟩
  have hIneg_nonempty : Nonempty Ineg := ⟨⟨i0, hi0⟩⟩
  have hk_pos : 0 < Fintype.card Ineg :=
    (Fintype.card_pos_iff).2 hIneg_nonempty
  exact Nat.ne_of_gt hk_pos

/-- convert a nonempty transformed-epigraph raw halfspace
presentation with nonpositive/negative last-coordinate data into finite split
packed constraints in the exact guarded normal form. -/
private lemma rawHalfspaces_to_finBlockPackedRepresentationData
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    {m : ℕ} {a : Fin m → Fin (n + 1) → ℝ} {α : Fin m → ℝ}
    (hRawPresentation :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        ⋂ i, dotSublevel (n + 1) (a i) (α i))
    (hLastCoeffNonpos : ∀ i : Fin m, a i (Fin.last n) ≤ 0)
    (hHasNegativeLastCoeff : ∃ i : Fin m, a i (Fin.last n) < 0) :
    ∃ (k m' : ℕ) (b : Fin m' → Fin n → ℝ) (β : Fin m' → ℝ),
      0 < k ∧ k ≤ m' ∧
        (((fun p => prodLinearEquiv_append (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
          (({z : Fin (n + 1) → ℝ |
              ∀ i : Fin m', (i : ℕ) < k →
                dotProduct z
                  (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
            {z : Fin (n + 1) → ℝ |
              ∀ i : Fin m', k ≤ (i : ℕ) →
                dotProduct z
                  (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) ∩
            (if k = 0 then
              {z : Fin (n + 1) → ℝ |
                0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
            else Set.univ)) := by
  classical
  let Ineg : Type := {i : Fin m // a i (Fin.last n) < 0}
  let Izero : Type := {i : Fin m // a i (Fin.last n) = 0}
  let k : ℕ := Fintype.card Ineg
  let l : ℕ := Fintype.card Izero
  let m' : ℕ := k + l
  let eNeg : Fin k ≃ Ineg := (Fintype.equivFin Ineg).symm
  let eZero : Fin l ≃ Izero := (Fintype.equivFin Izero).symm
  let b : Fin m' → Fin n → ℝ :=
    Fin.addCases
      (fun i j =>
        let ii : Ineg := eNeg i
        a ii.1 (Fin.castSucc j) / (-(a ii.1 (Fin.last n))))
      (fun i j =>
        let ii : Izero := eZero i
        a ii.1 (Fin.castSucc j))
  let β : Fin m' → ℝ :=
    Fin.addCases
      (fun i =>
        let ii : Ineg := eNeg i
        α ii.1 / (-(a ii.1 (Fin.last n))))
      (fun i =>
        let ii : Izero := eZero i
        α ii.1)
  have hk_ne_zero : k ≠ 0 :=
    negativeIndex_nonempty_implies_k_ne_zero_for_blockData
      (n := n) (m := m) (a := a) hHasNegativeLastCoeff
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne_zero
  have hk_le_m' : k ≤ m' := by
    dsimp [m']
    exact Nat.le_add_right k l
  have hRawEqSplitCore :
      (⋂ i : Fin m, dotSublevel (n + 1) (a i) (α i)) =
        ({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m', (i : ℕ) < k →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m', k ≤ (i : ℕ) →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) := by
    ext z
    have hActive_iff :
        ∀ j : Fin k,
          (dotProduct z
              (prodLinearEquiv_append_coord (n := n)
                (b (Fin.castAdd l j), (-1 : ℝ))) ≤
            β (Fin.castAdd l j))
            ↔ dotProduct z (a (eNeg j).1) ≤ α (eNeg j).1 := by
      intro j
      let ii : Ineg := eNeg j
      let t : ℝ := -(a ii.1 (Fin.last n))
      have ht_pos : 0 < t := by
        dsimp [t]
        linarith [ii.2]
      have hβ : β (Fin.castAdd l j) = α ii.1 / t := by
        simp [β, ii, t]
      have hnormal :
          prodLinearEquiv_append_coord (n := n)
              (b (Fin.castAdd l j), (-1 : ℝ)) =
            (1 / t) • a ii.1 := by
        ext u
        refine Fin.lastCases ?_ ?_ u
        · have hlastL :
              (prodLinearEquiv_append_coord (n := n)
                  (b (Fin.castAdd l j), (-1 : ℝ))) (Fin.last n) = (-1 : ℝ) := by
            have hlastPacked :=
              prodLinearEquivAppendCoord_last
                (n := n) (x0 := b (Fin.castAdd l j)) (μ0 := (-1 : ℝ))
            simpa using hlastPacked.symm
          have ht_ne : t ≠ 0 := ne_of_gt ht_pos
          calc
            (prodLinearEquiv_append_coord (n := n)
                (b (Fin.castAdd l j), (-1 : ℝ))) (Fin.last n)
                = (-1 : ℝ) := hlastL
            _ = (1 / t) * a ii.1 (Fin.last n) := by
                  have hlast : a ii.1 (Fin.last n) = -t := by
                    simp [t]
                  rw [hlast]
                  field_simp [ht_ne]
            _ = ((1 / t) • a ii.1) (Fin.last n) := by
                  simp [Pi.smul_apply]
        · intro u0
          have hcastL :
              (prodLinearEquiv_append_coord (n := n)
                  (b (Fin.castAdd l j), (-1 : ℝ))) (Fin.castSucc u0) =
                b (Fin.castAdd l j) u0 := by
            have hcastPacked :=
              prodLinearEquivAppendCoord_castSucc
                (n := n) (x0 := b (Fin.castAdd l j)) (μ0 := (-1 : ℝ)) (j0 := u0)
            simpa using hcastPacked.symm
          have hbcast :
              b (Fin.castAdd l j) u0 =
                a ii.1 (Fin.castSucc u0) / (-(a ii.1 (Fin.last n))) := by
            simp [b, ii]
          calc
            (prodLinearEquiv_append_coord (n := n)
                (b (Fin.castAdd l j), (-1 : ℝ))) (Fin.castSucc u0)
                = b (Fin.castAdd l j) u0 := hcastL
            _ = a ii.1 (Fin.castSucc u0) / (-(a ii.1 (Fin.last n))) := hbcast
            _ = (1 / t) * a ii.1 (Fin.castSucc u0) := by
                  rw [show -(a ii.1 (Fin.last n)) = t by simp [t]]
                  ring
            _ = ((1 / t) • a ii.1) (Fin.castSucc u0) := by
                  simp [Pi.smul_apply]
      have hdot :
          dotProduct z
              (prodLinearEquiv_append_coord (n := n)
                (b (Fin.castAdd l j), (-1 : ℝ))) =
            dotProduct z (a ii.1) / t := by
        calc
          dotProduct z
              (prodLinearEquiv_append_coord (n := n)
                (b (Fin.castAdd l j), (-1 : ℝ)))
              = dotProduct z ((1 / t) • a ii.1) := by rw [hnormal]
          _ = (1 / t) * dotProduct z (a ii.1) := by
                rw [dotProduct_smul, smul_eq_mul]
          _ = dotProduct z (a ii.1) / t := by ring
      constructor
      · intro hsplit
        have hdiv : dotProduct z (a ii.1) / t ≤ α ii.1 / t := by
          simpa [hβ, hdot] using hsplit
        have hmul : dotProduct z (a ii.1) ≤ (α ii.1 / t) * t :=
          (div_le_iff₀ ht_pos).1 hdiv
        have ht_ne : t ≠ 0 := ne_of_gt ht_pos
        have hrt : (α ii.1 / t) * t = α ii.1 := by
          field_simp [ht_ne]
        simpa [hrt] using hmul
      · intro hraw
        have hdiv : dotProduct z (a ii.1) / t ≤ α ii.1 / t :=
          div_le_div_of_nonneg_right hraw (le_of_lt ht_pos)
        simpa [hβ, hdot] using hdiv
    have hDomain_iff :
        ∀ j : Fin l,
          (dotProduct z
              (prodLinearEquiv_append_coord (n := n)
                (b (Fin.natAdd k j), (0 : ℝ))) ≤
            β (Fin.natAdd k j))
            ↔ dotProduct z (a (eZero j).1) ≤ α (eZero j).1 := by
      intro j
      let ii : Izero := eZero j
      have hβ : β (Fin.natAdd k j) = α ii.1 := by
        simp [β, ii]
      have hnormal :
          prodLinearEquiv_append_coord (n := n)
              (b (Fin.natAdd k j), (0 : ℝ)) =
            a ii.1 := by
        ext u
        refine Fin.lastCases ?_ ?_ u
        · have hlastL :
              (prodLinearEquiv_append_coord (n := n)
                  (b (Fin.natAdd k j), (0 : ℝ))) (Fin.last n) = (0 : ℝ) := by
            have hlastPacked :=
              prodLinearEquivAppendCoord_last
                (n := n) (x0 := b (Fin.natAdd k j)) (μ0 := (0 : ℝ))
            simpa using hlastPacked.symm
          calc
            (prodLinearEquiv_append_coord (n := n)
                (b (Fin.natAdd k j), (0 : ℝ))) (Fin.last n)
                = (0 : ℝ) := hlastL
            _ = a ii.1 (Fin.last n) := by simpa [ii] using (eZero j).2.symm
        · intro u0
          have hcastL :
              (prodLinearEquiv_append_coord (n := n)
                  (b (Fin.natAdd k j), (0 : ℝ))) (Fin.castSucc u0) =
                b (Fin.natAdd k j) u0 := by
            have hcastPacked :=
              prodLinearEquivAppendCoord_castSucc
                (n := n) (x0 := b (Fin.natAdd k j)) (μ0 := (0 : ℝ)) (j0 := u0)
            simpa using hcastPacked.symm
          have hbcast :
              b (Fin.natAdd k j) u0 = a ii.1 (Fin.castSucc u0) := by
            simp [b, ii]
          calc
            (prodLinearEquiv_append_coord (n := n)
                (b (Fin.natAdd k j), (0 : ℝ))) (Fin.castSucc u0)
                = b (Fin.natAdd k j) u0 := hcastL
            _ = a ii.1 (Fin.castSucc u0) := hbcast
      constructor
      · intro hsplit
        have hraw : dotProduct z (a ii.1) ≤ α ii.1 := by
          simpa [hnormal, hβ] using hsplit
        exact hraw
      · intro hraw
        simpa [hnormal, hβ] using hraw
    constructor
    · intro hzRaw
      have hzAll : ∀ i : Fin m, dotProduct z (a i) ≤ α i := by
        intro i
        have hzi : z ∈ dotSublevel (n + 1) (a i) (α i) :=
          Set.mem_iInter.1 hzRaw i
        simpa [Set.mem_ofPred_eq] using hzi
      have hzActiveCast :
          ∀ j : Fin k,
            dotProduct z
              (prodLinearEquiv_append_coord (n := n)
                (b (Fin.castAdd l j), (-1 : ℝ))) ≤ β (Fin.castAdd l j) := by
        intro j
        exact (hActive_iff j).2 (hzAll (eNeg j).1)
      have hzDomainNat :
          ∀ j : Fin l,
            dotProduct z
              (prodLinearEquiv_append_coord (n := n)
                (b (Fin.natAdd k j), (0 : ℝ))) ≤ β (Fin.natAdd k j) := by
        intro j
        exact (hDomain_iff j).2 (hzAll (eZero j).1)
      refine ⟨?_, ?_⟩
      · intro i hi
        let j : Fin k := ⟨(i : ℕ), hi⟩
        have hji : (Fin.castAdd l j : Fin m') = i := by
          ext
          simp [j]
        simpa [hji] using hzActiveCast j
      · intro i hi
        have him : (i : ℕ) < k + l := by
          change (i : ℕ) < m'
          exact i.is_lt
        have hjlt : (i : ℕ) - k < l := by
          omega
        let j : Fin l := ⟨(i : ℕ) - k, hjlt⟩
        have hji : (Fin.natAdd k j : Fin m') = i := by
          ext
          simp [j]
          omega
        simpa [hji] using hzDomainNat j
    · intro hzSplit
      rcases hzSplit with ⟨hzActive, hzDomain⟩
      refine Set.mem_iInter.2 ?_
      intro i
      have hpart : a i (Fin.last n) < 0 ∨ a i (Fin.last n) = 0 :=
        (lastCoord_nonpos_partition_neg_or_zero
          (n := n) (m := m) (a := a) hLastCoeffNonpos) i
      have hineq : dotProduct z (a i) ≤ α i := by
        cases hpart with
        | inl hneg =>
            let ii : Ineg := ⟨i, hneg⟩
            let j : Fin k := eNeg.symm ii
            have hlt : ((Fin.castAdd l j : Fin m') : ℕ) < k := by
              exact j.is_lt
            have hzj :
                dotProduct z
                    (prodLinearEquiv_append_coord (n := n)
                      (b (Fin.castAdd l j), (-1 : ℝ))) ≤
                  β (Fin.castAdd l j) :=
              hzActive (Fin.castAdd l j) hlt
            have hrawj : dotProduct z (a (eNeg j).1) ≤ α (eNeg j).1 :=
              (hActive_iff j).1 hzj
            have hej : eNeg j = ii := by
              dsimp [j]
              exact Equiv.apply_symm_apply eNeg ii
            simpa [ii, hej] using hrawj
        | inr hzero =>
            let ii : Izero := ⟨i, hzero⟩
            let j : Fin l := eZero.symm ii
            have hge : k ≤ ((Fin.natAdd k j : Fin m') : ℕ) := by
              exact Nat.le_add_right k (j : ℕ)
            have hzj :
                dotProduct z
                    (prodLinearEquiv_append_coord (n := n)
                      (b (Fin.natAdd k j), (0 : ℝ))) ≤
                  β (Fin.natAdd k j) :=
              hzDomain (Fin.natAdd k j) hge
            have hrawj : dotProduct z (a (eZero j).1) ≤ α (eZero j).1 :=
              (hDomain_iff j).1 hzj
            have hej : eZero j = ii := by
              dsimp [j]
              exact Equiv.apply_symm_apply eZero ii
            simpa [ii, hej] using hrawj
      simpa [Set.mem_ofPred_eq] using hineq
  have hGuardUniv :
      (if k = 0 then
        {z : Fin (n + 1) → ℝ |
          0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
      else Set.univ) = Set.univ := by
    have hk0 : k ≠ 0 := hk_ne_zero
    simp [hk0]
  refine ⟨k, m', b, β, hk_pos, hk_le_m', ?_⟩
  calc
    (((fun p => prodLinearEquiv_append (n := n) p) ''
        epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ))
        = (⋂ i : Fin m, dotSublevel (n + 1) (a i) (α i)) := by
            simpa using hRawPresentation
    _ =
      ({z : Fin (n + 1) → ℝ |
          ∀ i : Fin m', (i : ℕ) < k →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
        {z : Fin (n + 1) → ℝ |
          ∀ i : Fin m', k ≤ (i : ℕ) →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) :=
      hRawEqSplitCore
    _ =
      (({z : Fin (n + 1) → ℝ |
          ∀ i : Fin m', (i : ℕ) < k →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
        {z : Fin (n + 1) → ℝ |
          ∀ i : Fin m', k ≤ (i : ℕ) →
            dotProduct z
              (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) ∩
        (if k = 0 then
          {z : Fin (n + 1) → ℝ |
            0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
        else Set.univ)) := by
          simp [hGuardUniv, Set.inter_univ]

/-- once finite split packed-constraint data is available
for the transformed epigraph image, transport through the representation-image
identity and conclude equality of functions. -/
private lemma nonempty_forward_branch_finish_from_finBlockData
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    {k m' : ℕ} {b : Fin m' → Fin n → ℝ} {β : Fin m' → ℝ}
    (hk_le_m' : k ≤ m')
    (hSimgEqGuarded :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        (({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m', (i : ℕ) < k →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m', k ≤ (i : ℕ) →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) ∩
          (if k = 0 then
            {z : Fin (n + 1) → ℝ |
              0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
          else Set.univ))) :
    ∃ (k' m'' : ℕ) (b' : Fin m'' → Fin n → ℝ) (β' : Fin m'' → ℝ),
      k' ≤ m'' ∧
        f =
          fun x =>
            ((sSup {r : ℝ |
                ∃ i : Fin m'', (i : ℕ) < k' ∧ r = (∑ j, x j * b' i j) - β' i} : ℝ) : EReal) +
              extendedIndicator
                (C := {y | ∀ i : Fin m'', k' ≤ (i : ℕ) →
                  (∑ j, y j * b' i j) ≤ β' i})
                x := by
  let g : (Fin n → ℝ) → EReal :=
    fun x =>
      ((sSup {r : ℝ |
          ∃ i : Fin m', (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
        extendedIndicator
          (C := {y | ∀ i : Fin m', k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i})
          x
  have hSimgG :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) g) : Set (Fin (n + 1) → ℝ)) =
        (({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m', (i : ℕ) < k →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m', k ≤ (i : ℕ) →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) ∩
          (if k = 0 then
            {z : Fin (n + 1) → ℝ |
              0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
          else Set.univ)) := by
    simpa [g] using
      (representation_transformedImage_eq_constraints_with_lastCoord_guard
        (n := n) (k := k) (m := m') (hk := hk_le_m') (b := b) (β := β))
  have hSimgEq :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) g) : Set (Fin (n + 1) → ℝ)) := by
    calc
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ))
          =
        (({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m', (i : ℕ) < k →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m', k ≤ (i : ℕ) →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) ∩
          (if k = 0 then
            {z : Fin (n + 1) → ℝ |
              0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
          else Set.univ)) := hSimgEqGuarded
      _ =
        (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) g) : Set (Fin (n + 1) → ℝ)) := hSimgG.symm
  have hfg : f = g :=
    transformedImageCoord_eq_implies_function_eq
      (n := n) (f := f) (g := g) hSimgEq
  refine ⟨k, m', b, β, hk_le_m', ?_⟩
  simpa [g] using hfg

/-- from a nonempty transformed epigraph image and the repaired
polyhedral/non-`⊥` hypotheses, reconstruct a max-affine-plus-indicator representation. -/
private lemma polyhedral_nonbot_implies_representation_of_nonempty_transformedEpigraph
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hpolyNonbot :
      IsPolyhedralConvexFunction n f ∧
        (∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal)))
    (hNonempty :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)).Nonempty) :
    ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
      k ≤ m ∧
        f =
          fun x =>
            ((sSup {r : ℝ |
                ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
              extendedIndicator
                (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                  (∑ j, y j * b i j) ≤ β i})
                x := by
  rcases hpolyNonbot with ⟨hpoly, hnonbot⟩
  rcases
    nonempty_transformedEpigraphImage_unpack
      (n := n) (f := f) hNonempty with
    ⟨x0, μ0, hx0μ0⟩
  rcases
    nonempty_polyhedral_transformedImage_extract_rawHalfspaces
      (n := n) (f := f) hpoly with
    ⟨m, a, α, hRawHalfspaces⟩
  have hpolyData : IsPolyhedralConvexFunction n f := hpoly
  have hnonbotData : ∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal) := hnonbot
  have hWitnessFinite : f x0 ≤ (μ0 : EReal) := hx0μ0
  have hRawPresentation :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)) =
        ⋂ i, dotSublevel (n + 1) (a i) (α i) := hRawHalfspaces
  have hNonemptyData :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) : Set (Fin (n + 1) → ℝ)).Nonempty :=
    hNonempty
  have hLastCoeffNonpos :
      ∀ i : Fin m, a i (Fin.last n) ≤ 0 :=
    rawHalfspaces_lastCoord_nonpos
      (n := n) (m := m) (f := f) (a := a) (α := α)
      hRawPresentation hNonemptyData
  have hHasNegativeLastCoeff :
      ∃ i : Fin m, a i (Fin.last n) < 0 :=
    nonempty_nonbot_forces_negative_lastCoeff_constraint
      (n := n) (m := m) (f := f) (a := a) (α := α)
      hRawPresentation hNonemptyData hnonbotData
  let Ineg : Type := {i : Fin m // a i (Fin.last n) < 0}
  let Izero : Type := {i : Fin m // a i (Fin.last n) = 0}
  let k : ℕ := Fintype.card Ineg
  let l : ℕ := Fintype.card Izero
  let m' : ℕ := k + l
  have hk_ne_zero : k ≠ 0 :=
    negativeIndex_nonempty_implies_k_ne_zero_for_blockData
      (n := n) (m := m) (a := a) hHasNegativeLastCoeff
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne_zero
  have hk_le_m' : k ≤ m' := by
    dsimp [m']
    exact Nat.le_add_right k l
  have hPartitionNegOrZero :
      ∀ i : Fin m, a i (Fin.last n) < 0 ∨ a i (Fin.last n) = 0 :=
    lastCoord_nonpos_partition_neg_or_zero
      (n := n) (m := m) (a := a) hLastCoeffNonpos
  have hRepresentationSkeletonReady :
      0 < k ∧ k ≤ m' ∧
        (∀ i : Fin m, a i (Fin.last n) < 0 ∨ a i (Fin.last n) = 0) := by
    exact ⟨hk_pos, hk_le_m', hPartitionNegOrZero⟩
  have hpolyDataKeep : IsPolyhedralConvexFunction n f := hpolyData
  have hWitnessFiniteKeep : f x0 ≤ (μ0 : EReal) := hWitnessFinite
  have hRepresentationSkeletonReadyKeep :
      0 < k ∧ k ≤ m' ∧
        (∀ i : Fin m, a i (Fin.last n) < 0 ∨ a i (Fin.last n) = 0) :=
    hRepresentationSkeletonReady
  rcases
    rawHalfspaces_to_finBlockPackedRepresentationData
      (n := n) (f := f) (m := m) (a := a) (α := α)
      hRawPresentation hLastCoeffNonpos hHasNegativeLastCoeff with
    ⟨k', m'', b', β', _hk'_pos, hk'_le_m'', hSimgEqGuarded⟩
  exact
    nonempty_forward_branch_finish_from_finBlockData
      (n := n) (f := f) (k := k') (m' := m'') (b := b') (β := β')
      hk'_le_m'' hSimgEqGuarded

/-- any max-affine-plus-indicator representation induces
`IsPolyhedralConvexFunction` via transformed-epigraph polyhedrality. -/
private lemma representation_implies_polyhedralConvexFunction_via_transformedImage
    {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hrepr :
      ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        k ≤ m ∧
          f =
            (fun x =>
              ((sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧
                    r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                extendedIndicator
                  (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                    (∑ j, y j * b i j) ≤ β i})
                  x)) :
    IsPolyhedralConvexFunction n f := by
  rcases hrepr with ⟨k, m, b, β, hk, hEq⟩
  subst hEq
  let g : (Fin n → ℝ) → EReal :=
    fun x =>
      ((sSup {r : ℝ |
          ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
        extendedIndicator
          (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
            (∑ j, y j * b i j) ≤ β i})
          x
  have hpointwise_nonbot : ∀ x : Fin n → ℝ, g x ≠ (⊥ : EReal) := by
    intro x
    simpa [g] using
      (rhsRepresentation_ne_bot
        (n := n) (k := k) (m := m) (b := b) (β := β) (x := x))
  have hpolyLifted :
      IsPolyhedralConvexSet (n + 1)
        ({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, (i : ℕ) < k →
              dotProduct z (Fin.cases (-1 : ℝ) (b i)) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, k ≤ (i : ℕ) →
              dotProduct z (Fin.cases (0 : ℝ) (b i)) ≤ β i}) :=
    liftedConstraintIntersection_polyhedral
      (n := n) (k := k) (m := m) b β
  have hconvLifted :
      Convex ℝ
        ({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, (i : ℕ) < k →
              dotProduct z (Fin.cases (-1 : ℝ) (b i)) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, k ≤ (i : ℕ) →
              dotProduct z (Fin.cases (0 : ℝ) (b i)) ≤ β i}) :=
    coordinatePolyhedral_convex
      (n := n + 1)
      (C :=
        {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, (i : ℕ) < k →
              dotProduct z (Fin.cases (-1 : ℝ) (b i)) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, k ≤ (i : ℕ) →
              dotProduct z (Fin.cases (0 : ℝ) (b i)) ≤ β i})
      hpolyLifted
  have hnonbotG : ∀ x : Fin n → ℝ, g x ≠ (⊥ : EReal) := hpointwise_nonbot
  have hkData : k ≤ m := hk
  have hconvLiftedData :
      Convex ℝ
        ({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, (i : ℕ) < k →
              dotProduct z (Fin.cases (-1 : ℝ) (b i)) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, k ≤ (i : ℕ) →
              dotProduct z (Fin.cases (0 : ℝ) (b i)) ≤ β i}) :=
    hconvLifted
  have hImageEqGuarded :
      (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) g) : Set (Fin (n + 1) → ℝ)) =
        (({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, (i : ℕ) < k →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, k ≤ (i : ℕ) →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) ∩
          (if k = 0 then
            {z : Fin (n + 1) → ℝ |
              0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
          else Set.univ)) :=
    representation_transformedImage_eq_constraints_with_lastCoord_guard
      (n := n) (k := k) (m := m) hk b β
  have hpolyGuarded :
      IsPolyhedralConvexSet (n + 1)
        (({z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, (i : ℕ) < k →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (-1 : ℝ))) ≤ β i} ∩
          {z : Fin (n + 1) → ℝ |
            ∀ i : Fin m, k ≤ (i : ℕ) →
              dotProduct z
                (prodLinearEquiv_append_coord (n := n) (b i, (0 : ℝ))) ≤ β i}) ∩
          (if k = 0 then
            {z : Fin (n + 1) → ℝ |
              0 ≤ ((prodLinearEquiv_append_coord (n := n)).symm z).2}
          else Set.univ)) :=
    guardedSplitConstraintSet_polyhedral
      (n := n) (k := k) (m := m) b β
  have hpolyImage :
      IsPolyhedralConvexSet (n + 1)
        (((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) g) : Set (Fin (n + 1) → ℝ)) := by
    simpa [hImageEqGuarded] using hpolyGuarded
  have hconvG : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) g :=
    convexFunctionOn_of_polyhedralTransformedEpigraph
      (n := n) (g := g) hpolyImage
  exact ⟨hconvG, hpolyImage⟩

/-- Text 19.0.9: A convex function `f` on `ℝ^n` is polyhedral convex iff it can be expressed as
`f = h + δ(· | C)`, where `h(x)` is the maximum of finitely many affine functions
`⟨x, b_i⟩ - β_i`, and `C` is the intersection of finitely many closed half-spaces
`⟨x, b_i⟩ ≤ β_i`. In this `EReal` formalization, the codomain condition
`f : ℝ^n → (-∞, +∞]` is encoded by the pointwise non-`⊥` hypothesis. -/
theorem iff_maxAffine_add_extendedIndicator
    (n : ℕ) (f : (Fin n → ℝ) → EReal) :
    (IsPolyhedralConvexFunction n f ∧
      (∀ x : Fin n → ℝ, f x ≠ (⊥ : EReal))) ↔
      ∃ (k m : ℕ) (b : Fin m → Fin n → ℝ) (β : Fin m → ℝ),
        k ≤ m ∧
          f =
            fun x =>
              ((sSup {r : ℝ |
                  ∃ i : Fin m, (i : ℕ) < k ∧ r = (∑ j, x j * b i j) - β i} : ℝ) : EReal) +
                extendedIndicator
                  (C := {y | ∀ i : Fin m, k ≤ (i : ℕ) →
                    (∑ j, y j * b i j) ≤ β i})
                  x := by
  constructor
  · intro hpolyNonbot
    by_cases hEmpty :
        ((fun p => prodLinearEquiv_append (n := n) p) ''
          epigraph (Set.univ : Set (Fin n → ℝ)) f) = ∅
    · exact
        polyhedral_nonbot_implies_representation_of_empty_transformedEpigraph
          (n := n) (f := f) hpolyNonbot hEmpty
    · exact
        let S : Set (Fin (n + 1) → ℝ) :=
          ((fun p => prodLinearEquiv_append (n := n) p) ''
            epigraph (Set.univ : Set (Fin n → ℝ)) f)
        let hNonempty : S.Nonempty := by
              by_contra hNotNonempty
              have hSempty : S = ∅ := Set.not_nonempty_iff_eq_empty.1 hNotNonempty
              have hSempty' :
                  ((fun p => prodLinearEquiv_append (n := n) p) ''
                    epigraph (Set.univ : Set (Fin n → ℝ)) f) = ∅ := by
                simpa [S] using hSempty
              exact hEmpty hSempty'
        have hImageNonempty :
            (((fun p => prodLinearEquiv_append (n := n) p) ''
              epigraph (Set.univ : Set (Fin n → ℝ)) f) :
                Set (Fin (n + 1) → ℝ)).Nonempty := by
          simpa [S] using hNonempty
        polyhedral_nonbot_implies_representation_of_nonempty_transformedEpigraph
          (n := n) (f := f) hpolyNonbot hImageNonempty
  · intro hrepr
    refine ⟨?_, ?_⟩
    · exact
        representation_implies_polyhedralConvexFunction_via_transformedImage
          (n := n) (f := f) hrepr
    · exact
        representation_implies_pointwise_nonbot_sideCondition
          (n := n) (f := f) hrepr

end PolyhedralConvexFunction
