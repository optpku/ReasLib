module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

public import ReasLib.Optimization.MixedBinary
import ReasLib.Optimization.MixedPolyhedron.Recession
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mixed-binary representations and a common recession cone

A nonempty subset of the mixed lattice is mixed-binary linear representable
exactly when it is a finite union of nonempty mixed-integer slices of
rational polyhedra with a common ambient recession cone. Fixing the binary
variables gives the slices in one direction. In the other direction, a
binary selector activates one component, and the shared recession cone
accounts for contributions from inactive components.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Chapter 4.
-/

public section

open scoped BigOperators Matrix MixedIntegerNotation
open ReasLib.Optimization.IntegerProgramming

/-- Every explicit rational mixed-system presentation is rational in the mixed ambient space. -/
private lemma rational_mixed_polyhedron_is_rational
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ)
    (G : Matrix (Fin m) (Fin p) ℚ)
    (b : Fin m → ℚ) :
    is_rational_mixed_polyhedron (rational_mixed_polyhedron A G b) := by
  -- The displayed blocks give the rational presentation.
  exact (is_rational_mixed_polyhedron_iff).2 ⟨m, A, G, b, rfl⟩

/-- A finite family of rational mixed polyhedra admits explicit
componentwise rational matrix presentations. -/
private lemma existsExplicitPresentation_of_rationalMixedPolyhedronFamily
    {n p l : ℕ}
    (Q : Fin l → Set (MixedRealPoint n p))
    (hQ_rational : ∀ i : Fin l, is_rational_mixed_polyhedron (Q i)) :
    ∃ m : Fin l → ℕ,
      ∃ A : ∀ i : Fin l, Matrix (Fin (m i)) (Fin n) ℚ,
        ∃ G : ∀ i : Fin l, Matrix (Fin (m i)) (Fin p) ℚ,
          ∃ b : ∀ i : Fin l, Fin (m i) → ℚ,
            ∀ i : Fin l, Q i = rational_mixed_polyhedron (A i) (G i) (b i) := by
  have hpresent :
      ∀ i : Fin l,
        ∃ m : ℕ,
          ∃ A : Matrix (Fin m) (Fin n) ℚ,
            ∃ G : Matrix (Fin m) (Fin p) ℚ,
              ∃ b : Fin m → ℚ,
                Q i = rational_mixed_polyhedron A G b := by
    intro i
    -- Expand rationality of the `i`th component into an explicit mixed-system presentation.
    exact (is_rational_mixed_polyhedron_iff).1 (hQ_rational i)
  -- Choose one explicit rational presentation for every retained component.
  choose m A G b hQ_eq using hpresent
  exact ⟨m, A, G, b, hQ_eq⟩

/-- Nonempty mixed-integer components yield nonempty ambient
polyhedra after rewriting through an explicit presentation. -/
private lemma nonemptyExplicitPresentation_of_nonemptyMixedIntegerFamily
    {n p l : ℕ}
    {Q : Fin l → Set (MixedRealPoint n p)}
    {m : Fin l → ℕ}
    {A : ∀ i : Fin l, Matrix (Fin (m i)) (Fin n) ℚ}
    {G : ∀ i : Fin l, Matrix (Fin (m i)) (Fin p) ℚ}
    {b : ∀ i : Fin l, Fin (m i) → ℚ}
    (hQ_eq : ∀ i : Fin l, Q i = rational_mixed_polyhedron (A i) (G i) (b i))
    (hQ_nonempty : ∀ i : Fin l, Set.Nonempty (mixed_integer_points (Q i))) :
    ∀ i : Fin l, Set.Nonempty (rational_mixed_polyhedron (A i) (G i) (b i)) := by
  intro i
  -- Forget integrality first, then transport the resulting ambient point through `hQ_eq`.
  simpa [hQ_eq i] using
    (nonempty_of_mixed_integer_points_nonempty (P := Q i) (hQ_nonempty i))

/-- Equal recession cones transport through explicit componentwise
rational presentations. -/
private lemma recessionCone_eq_of_explicitPresentationFamily
    {n p l : ℕ}
    {Q : Fin l → Set (MixedRealPoint n p)}
    {m : Fin l → ℕ}
    {A : ∀ i : Fin l, Matrix (Fin (m i)) (Fin n) ℚ}
    {G : ∀ i : Fin l, Matrix (Fin (m i)) (Fin p) ℚ}
    {b : ∀ i : Fin l, Fin (m i) → ℚ}
    (hQ_eq : ∀ i : Fin l, Q i = rational_mixed_polyhedron (A i) (G i) (b i))
    (hQ_recession : ∀ i j : Fin l, recessionCone ℝ (Q i) = recessionCone ℝ (Q j)) :
    ∀ i j : Fin l,
      recessionCone ℝ (rational_mixed_polyhedron (A i) (G i) (b i)) =
        recessionCone ℝ (rational_mixed_polyhedron (A j) (G j) (b j)) := by
  intro i j
  -- Rewriting both components through `hQ_eq` turns this into the original family equality.
  simpa [hQ_eq i, hQ_eq j] using hQ_recession i j

/-- If a nonempty rational mixed polyhedron is satisfied with right-hand
side scaled by the zero selector, then the witness is already a recession direction. -/
private lemma mem_recessionCone_of_selector_eq_zero
    {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℚ}
    {G : Matrix (Fin m) (Fin p) ℚ}
    {b : Fin m → ℚ}
    (hP_nonempty : Set.Nonempty (rational_mixed_polyhedron A G b))
    {u : MixedRealPoint n p}
    (hu :
      (A.map (Rat.castHom ℝ)) *ᵥ u.1 + (G.map (Rat.castHom ℝ)) *ᵥ u.2 ≤
        fun i : Fin m ↦ (0 : ℝ) * (b i : ℝ)) :
    u ∈ recessionCone ℝ (rational_mixed_polyhedron A G b) := by
  -- Normalize the homogeneous zero-selector inequalities to the recession-cone owner.
  rw [mem_recessionCone_rationalMixedPolyhedron_iff_of_nonempty
    (hP_nonempty := hP_nonempty) (d := u)]
  intro i
  simpa using hu i

/-- The lifted real auxiliary block stores one mixed-space copy for
each component of the shared-recession family. -/
private abbrev SharedRecessionLiftAux
    (n p l : ℕ) : Type :=
  (Fin l × Fin n) ⊕ (Fin l × Fin p)

/-- The direct one-hot lifted system has one row family for component
constraints, two row families for each reconstruction equality, and two selector-sum rows. -/
private inductive SharedRecessionLiftRow
    {n p l : ℕ} (mQ : Fin l → ℕ) : Type
  | component : (i : Fin l) → Fin (mQ i) → SharedRecessionLiftRow mQ
  | intEqLe : Fin n → SharedRecessionLiftRow mQ
  | intEqGe : Fin n → SharedRecessionLiftRow mQ
  | realEqLe : Fin p → SharedRecessionLiftRow mQ
  | realEqGe : Fin p → SharedRecessionLiftRow mQ
  | selectorUpper : SharedRecessionLiftRow mQ
  | selectorLower : SharedRecessionLiftRow mQ
deriving Fintype, DecidableEq

/-- Read the `i`th mixed component copy from the lifted auxiliary real
coordinates. -/
private def sharedRecessionLiftPart
    {n p l : ℕ}
    (y : SharedRecessionLiftAux n p l → ℝ) (i : Fin l) : MixedRealPoint n p :=
  (fun j ↦ y (Sum.inl (i, j)), fun j ↦ y (Sum.inr (i, j)))

/-- The visible integer block of the direct shared-recession lift only
appears in the reconstruction rows. -/
private def sharedRecessionLiftAint
    {n p l : ℕ}
    (mQ : Fin l → ℕ) :
    Matrix (SharedRecessionLiftRow (n := n) (p := p) mQ) (Fin n) ℚ :=
  fun row j ↦
    match row with
    | .intEqLe j' => if j = j' then 1 else 0
    | .intEqGe j' => if j = j' then -1 else 0
    | _ => 0

/-- The visible real block of the direct shared-recession lift only
appears in the reconstruction rows. -/
private def sharedRecessionLiftAreal
    {n p l : ℕ}
    (mQ : Fin l → ℕ) :
    Matrix (SharedRecessionLiftRow (n := n) (p := p) mQ) (Fin p) ℚ :=
  fun row j ↦
    match row with
    | .realEqLe j' => if j = j' then 1 else 0
    | .realEqGe j' => if j = j' then -1 else 0
    | _ => 0

/-- The auxiliary real block stores one copy of each component point
and supplies the reconstruction coefficients. -/
private def sharedRecessionLiftAuxMatrix
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ) :
    Matrix (SharedRecessionLiftRow (n := n) (p := p) mQ) (SharedRecessionLiftAux n p l) ℚ :=
  fun row a ↦
    match row, a with
    | .component i t, Sum.inl ij => if ij.1 = i then AintQ i t ij.2 else 0
    | .component i t, Sum.inr ij => if ij.1 = i then ArealQ i t ij.2 else 0
    | .intEqLe j, Sum.inl ij => if ij.2 = j then -1 else 0
    | .intEqGe j, Sum.inl ij => if ij.2 = j then 1 else 0
    | .realEqLe j, Sum.inr ij => if ij.2 = j then -1 else 0
    | .realEqGe j, Sum.inr ij => if ij.2 = j then 1 else 0
    | _, _ => 0

/-- The selector block scales component right-hand sides and imposes the
one-hot sum constraints. -/
private def sharedRecessionLiftSelectorMatrix
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ) :
    Matrix (SharedRecessionLiftRow (n := n) (p := p) mQ) (Fin l) ℚ :=
  fun row i ↦
    match row with
    | .component i' t => if i = i' then -(bQ i' t) else 0
    | .selectorUpper => 1
    | .selectorLower => -1
    | _ => 0

/-- Every non-selector row of the direct shared-recession lift has
right-hand side `0`, while the selector rows encode `∑ z_i ≤ 1` and `1 ≤ ∑ z_i`. -/
private def sharedRecessionLiftRhs
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ) :
    SharedRecessionLiftRow (n := n) (p := p) mQ → ℚ
  | .selectorUpper => 1
  | .selectorLower => -1
  | _ => 0

/-- A rational singleton row selects one active coordinate after
casting to `ℝ`. -/
private lemma sumCastIteMul_eq_active
    {k : ℕ}
    (f : Fin k → ℝ)
    (i : Fin k)
    (c : ℚ) :
    ∑ j : Fin k, (((if j = i then c else 0 : ℚ) : ℝ) * f j) = (c : ℝ) * f i := by
  -- Only the active coordinate survives the singleton-weighted finite sum.
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- A copied block indexed by the outer component collapses to the
active component after casting its rational coefficients to `ℝ`. -/
private lemma sumProdCastIteMul_eq_activeOuter
    {l k : ℕ}
    (f : Fin l → Fin k → ℝ)
    (i : Fin l)
    (c : Fin k → ℚ) :
    ∑ ij : Fin l × Fin k, (((if ij.1 = i then c ij.2 else 0 : ℚ) : ℝ) * f ij.1 ij.2) =
      ∑ j : Fin k, (c j : ℝ) * f i j := by
  -- Expand by outer component and discard the inactive copied blocks.
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi']
  · simp

/-- A copied block indexed by one visible coordinate collapses to that
coordinate across every component copy. -/
private lemma sumProdCastIteMul_eq_activeInner
    {l k : ℕ}
    (f : Fin l → Fin k → ℝ)
    (u : Fin k)
    (c : ℚ) :
    ∑ ij : Fin l × Fin k, (((if ij.2 = u then c else 0 : ℚ) : ℝ) * f ij.1 ij.2) =
      ∑ i : Fin l, (c : ℝ) * f i u := by
  -- Expand the product sum row-by-row and collapse each inner singleton at `u`.
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro i hi
  simpa using sumCastIteMul_eq_active (f := fun j ↦ f i j) u c

/-- A component row of the direct lifted system is exactly the
corresponding component inequality for `sharedRecessionLiftPart y i`, with right-hand side scaled
by the selector coordinate `z i`. -/
private lemma sharedRecessionLift_componentRow_eval
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    (y : SharedRecessionLiftAux n p l → ℝ)
    (z : Fin l → ℤ)
    (i : Fin l)
    (t : Fin (mQ i)) :
    (fun a : SharedRecessionLiftAux n p l ↦
        (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
          (SharedRecessionLiftRow.component (n := n) (p := p) i t) a : ℝ)) ⬝ᵥ y +
    (fun j : Fin l ↦
        (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
          (SharedRecessionLiftRow.component (n := n) (p := p) i t) j : ℝ)) ⬝ᵥ
        (fun j ↦ (z j : ℝ)) =
      ((((AintQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).1) +
          (((ArealQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).2)) t -
        (z i : ℝ) * (bQ i t : ℝ) := by
  have hInt :
      ∑ ij : Fin l × Fin n,
          (((if ij.1 = i then AintQ i t ij.2 else 0 : ℚ) : ℝ) * y (Sum.inl ij)) =
        (((AintQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).1) t := by
    -- Collapse the copied integer block to the active component `i`.
    rw [sumProdCastIteMul_eq_activeOuter
      (f := fun i' j ↦ y (Sum.inl (i', j))) (i := i) (c := fun j ↦ AintQ i t j)]
    simp [Matrix.mulVec, dotProduct, sharedRecessionLiftPart]
  have hReal :
      ∑ ij : Fin l × Fin p,
          (((if ij.1 = i then ArealQ i t ij.2 else 0 : ℚ) : ℝ) * y (Sum.inr ij)) =
        (((ArealQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).2) t := by
    -- The copied real block collapses in the same way.
    rw [sumProdCastIteMul_eq_activeOuter
      (f := fun i' j ↦ y (Sum.inr (i', j))) (i := i) (c := fun j ↦ ArealQ i t j)]
    simp [Matrix.mulVec, dotProduct, sharedRecessionLiftPart]
  have hSel :
      ∑ j : Fin l, (((if j = i then -(bQ i t) else 0 : ℚ) : ℝ) * (z j : ℝ)) =
        ((-(bQ i t) : ℚ) : ℝ) * (z i : ℝ) := by
    -- The selector block contributes only the active right-hand-side scaling term.
    simpa using sumCastIteMul_eq_active (f := fun j ↦ (z j : ℝ)) i (-(bQ i t))
  -- Split the sum-type auxiliary dot product, then rewrite every block in its stable normal form.
  calc
    (fun a : SharedRecessionLiftAux n p l ↦
        (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
          (SharedRecessionLiftRow.component (n := n) (p := p) i t) a : ℝ)) ⬝ᵥ y +
      (fun j : Fin l ↦
          (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
            (SharedRecessionLiftRow.component (n := n) (p := p) i t) j : ℝ)) ⬝ᵥ
          (fun j ↦ (z j : ℝ)) =
        (∑ ij : Fin l × Fin n,
            (((if ij.1 = i then AintQ i t ij.2 else 0 : ℚ) : ℝ) * y (Sum.inl ij))) +
          (∑ ij : Fin l × Fin p,
            (((if ij.1 = i then ArealQ i t ij.2 else 0 : ℚ) : ℝ) * y (Sum.inr ij))) +
          ∑ j : Fin l, (((if j = i then -(bQ i t) else 0 : ℚ) : ℝ) * (z j : ℝ)) := by
            simp [dotProduct, Fintype.sum_sum_type, sharedRecessionLiftAuxMatrix,
              sharedRecessionLiftSelectorMatrix, add_assoc, add_left_comm, add_comm]
    _ =
        (((AintQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).1) t +
          (((ArealQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).2) t +
          (((-(bQ i t) : ℚ) : ℝ) * (z i : ℝ)) := by
            rw [hInt, hReal, hSel]
    _ =
        ((((AintQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).1) +
            (((ArealQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).2)) t -
          (z i : ℝ) * (bQ i t : ℝ) := by
            simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_comm, mul_left_comm,
              mul_assoc]

/-- The `intEqLe` row rewrites to `xy.1 u - ∑ i, (sharedRecessionLiftPart y i).1 u`. -/
private lemma sharedRecessionLift_intEqLe_row_eval
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (xy : MixedRealPoint n p)
    (y : SharedRecessionLiftAux n p l → ℝ)
    (u : Fin n) :
    (fun j : Fin n ↦
      (sharedRecessionLiftAint (n := n) (p := p) mQ
        (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ
        xy.1 +
    (fun a : SharedRecessionLiftAux n p l ↦
        (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
          (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
      xy.1 u - ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
  have hVisible :
      (fun j : Fin n ↦
        (sharedRecessionLiftAint (n := n) (p := p) mQ
          (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.1 =
        xy.1 u := by
    -- The visible singleton row keeps only coordinate `u`.
    simpa [dotProduct, sharedRecessionLiftAint] using
      sumCastIteMul_eq_active (f := xy.1) u 1
  have hAux :
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
        ∑ i : Fin l, (-1 : ℝ) * (sharedRecessionLiftPart y i).1 u := by
    -- The copied integer block contributes the negative sum of the `u`th coordinates.
    calc
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
          ∑ ij : Fin l × Fin n, (((if ij.2 = u then (-1 : ℚ) else 0 : ℚ) : ℝ) * y (Sum.inl ij)) := by
            simp [dotProduct, Fintype.sum_sum_type, sharedRecessionLiftAuxMatrix]
      _ = ∑ i : Fin l, ((-1 : ℚ) : ℝ) * y (Sum.inl (i, u)) := by
            rw [sumProdCastIteMul_eq_activeInner
              (f := fun i j ↦ y (Sum.inl (i, j))) (u := u) (c := (-1 : ℚ))]
      _ = ∑ i : Fin l, (-1 : ℝ) * (sharedRecessionLiftPart y i).1 u := by
            simp [sharedRecessionLiftPart]
  -- Normalize the visible row and the copied block separately before recombining them.
  calc
    (fun j : Fin n ↦
      (sharedRecessionLiftAint (n := n) (p := p) mQ
        (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ
        xy.1 +
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
        xy.1 u + ∑ i : Fin l, (-1 : ℝ) * (sharedRecessionLiftPart y i).1 u := by
          rw [hVisible, hAux]
    _ = xy.1 u + ∑ i : Fin l, -((sharedRecessionLiftPart y i).1 u) := by
          simp
    _ = xy.1 u + -(∑ i : Fin l, (sharedRecessionLiftPart y i).1 u) := by
          rw [Finset.sum_neg_distrib]
    _ = xy.1 u - ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
          simp [sub_eq_add_neg]

/-- The `intEqGe` row rewrites to `-xy.1 u + ∑ i, (sharedRecessionLiftPart y i).1 u`. -/
private lemma sharedRecessionLift_intEqGe_row_eval
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (xy : MixedRealPoint n p)
    (y : SharedRecessionLiftAux n p l → ℝ)
    (u : Fin n) :
    (fun j : Fin n ↦
      (sharedRecessionLiftAint (n := n) (p := p) mQ
        (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ
        xy.1 +
    (fun a : SharedRecessionLiftAux n p l ↦
        (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
          (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
      -xy.1 u + ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
  have hVisible :
      (fun j : Fin n ↦
        (sharedRecessionLiftAint (n := n) (p := p) mQ
          (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.1 =
        -xy.1 u := by
    -- The visible singleton row keeps coordinate `u` with the opposite sign.
    simpa [dotProduct, sharedRecessionLiftAint] using
      sumCastIteMul_eq_active (f := xy.1) u (-1)
  have hAux :
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
        ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
    -- The copied integer block now contributes with positive sign.
    calc
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
          ∑ ij : Fin l × Fin n, (((if ij.2 = u then (1 : ℚ) else 0 : ℚ) : ℝ) * y (Sum.inl ij)) := by
            simp [dotProduct, Fintype.sum_sum_type, sharedRecessionLiftAuxMatrix]
      _ = ∑ i : Fin l, ((1 : ℚ) : ℝ) * y (Sum.inl (i, u)) := by
            rw [sumProdCastIteMul_eq_activeInner
              (f := fun i j ↦ y (Sum.inl (i, j))) (u := u) (c := (1 : ℚ))]
      _ = ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
            simp [sharedRecessionLiftPart]
  -- The opposite-sign reconstruction row is now a direct sum of the visible and copied parts.
  calc
    (fun j : Fin n ↦
      (sharedRecessionLiftAint (n := n) (p := p) mQ
        (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ
        xy.1 +
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
        -xy.1 u + ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
          rw [hVisible, hAux]

/-- The `realEqLe` row rewrites to `xy.2 u - ∑ i, (sharedRecessionLiftPart y i).2 u`. -/
private lemma sharedRecessionLift_realEqLe_row_eval
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (xy : MixedRealPoint n p)
    (y : SharedRecessionLiftAux n p l → ℝ)
    (u : Fin p) :
    (fun j : Fin p ↦
      (sharedRecessionLiftAreal (n := n) (p := p) mQ
        (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ
        xy.2 +
    (fun a : SharedRecessionLiftAux n p l ↦
        (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
          (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
      xy.2 u - ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
  have hVisible :
      (fun j : Fin p ↦
        (sharedRecessionLiftAreal (n := n) (p := p) mQ
          (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.2 =
        xy.2 u := by
    -- The visible real singleton row keeps only coordinate `u`.
    simpa [dotProduct, sharedRecessionLiftAreal] using
      sumCastIteMul_eq_active (f := xy.2) u 1
  have hAux :
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
        ∑ i : Fin l, (-1 : ℝ) * (sharedRecessionLiftPart y i).2 u := by
    -- The copied real block contributes the negative sum of the `u`th coordinates.
    calc
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
          ∑ ij : Fin l × Fin p, (((if ij.2 = u then (-1 : ℚ) else 0 : ℚ) : ℝ) * y (Sum.inr ij)) := by
            simp [dotProduct, Fintype.sum_sum_type, sharedRecessionLiftAuxMatrix]
      _ = ∑ i : Fin l, ((-1 : ℚ) : ℝ) * y (Sum.inr (i, u)) := by
            rw [sumProdCastIteMul_eq_activeInner
              (f := fun i j ↦ y (Sum.inr (i, j))) (u := u) (c := (-1 : ℚ))]
      _ = ∑ i : Fin l, (-1 : ℝ) * (sharedRecessionLiftPart y i).2 u := by
            simp [sharedRecessionLiftPart]
  -- The real reconstruction row is the same normalization pattern as the integer one.
  calc
    (fun j : Fin p ↦
      (sharedRecessionLiftAreal (n := n) (p := p) mQ
        (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ
        xy.2 +
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
        xy.2 u + ∑ i : Fin l, (-1 : ℝ) * (sharedRecessionLiftPart y i).2 u := by
          rw [hVisible, hAux]
    _ = xy.2 u + ∑ i : Fin l, -((sharedRecessionLiftPart y i).2 u) := by
          simp
    _ = xy.2 u + -(∑ i : Fin l, (sharedRecessionLiftPart y i).2 u) := by
          rw [Finset.sum_neg_distrib]
    _ = xy.2 u - ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
          simp [sub_eq_add_neg]

/-- The `realEqGe` row rewrites to `-xy.2 u + ∑ i, (sharedRecessionLiftPart y i).2 u`. -/
private lemma sharedRecessionLift_realEqGe_row_eval
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (xy : MixedRealPoint n p)
    (y : SharedRecessionLiftAux n p l → ℝ)
    (u : Fin p) :
    (fun j : Fin p ↦
      (sharedRecessionLiftAreal (n := n) (p := p) mQ
        (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ
        xy.2 +
    (fun a : SharedRecessionLiftAux n p l ↦
        (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
          (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
      -xy.2 u + ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
  have hVisible :
      (fun j : Fin p ↦
        (sharedRecessionLiftAreal (n := n) (p := p) mQ
          (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.2 =
        -xy.2 u := by
    -- The visible real singleton row keeps coordinate `u` with the opposite sign.
    simpa [dotProduct, sharedRecessionLiftAreal] using
      sumCastIteMul_eq_active (f := xy.2) u (-1)
  have hAux :
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
        ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
    -- The copied real block now contributes with positive sign.
    calc
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
          ∑ ij : Fin l × Fin p, (((if ij.2 = u then (1 : ℚ) else 0 : ℚ) : ℝ) * y (Sum.inr ij)) := by
            simp [dotProduct, Fintype.sum_sum_type, sharedRecessionLiftAuxMatrix]
      _ = ∑ i : Fin l, ((1 : ℚ) : ℝ) * y (Sum.inr (i, u)) := by
            rw [sumProdCastIteMul_eq_activeInner
              (f := fun i j ↦ y (Sum.inr (i, j))) (u := u) (c := (1 : ℚ))]
      _ = ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
            simp [sharedRecessionLiftPart]
  -- The opposite-sign real row is now the direct sum of the visible and copied parts.
  calc
    (fun j : Fin p ↦
      (sharedRecessionLiftAreal (n := n) (p := p) mQ
        (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ
        xy.2 +
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y =
        -xy.2 u + ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
          rw [hVisible, hAux]

/-- Reindexing the row and auxiliary finite types preserves membership
in the mixed-binary projection system. -/
private theorem mem_mixed_binary_linear_projection_rowAux_reindex_iff
    {n p q : ℕ}
    {ρ μ : Type*}
    [Fintype ρ] [Fintype μ]
    (Aint : Matrix ρ (Fin n) ℚ)
    (Areal : Matrix ρ (Fin p) ℚ)
    (B : Matrix ρ μ ℚ)
    (C : Matrix ρ (Fin q) ℚ)
    (d : ρ → ℚ)
    {xy : MixedRealPoint n p} :
    let AintFin : Matrix (Fin (Fintype.card ρ)) (Fin n) ℚ :=
      Aint.reindex (Fintype.equivFin ρ) (Equiv.refl (Fin n))
    let ArealFin : Matrix (Fin (Fintype.card ρ)) (Fin p) ℚ :=
      Areal.reindex (Fintype.equivFin ρ) (Equiv.refl (Fin p))
    let BFin : Matrix (Fin (Fintype.card ρ)) (Fin (Fintype.card μ)) ℚ :=
      B.reindex (Fintype.equivFin ρ) (Fintype.equivFin μ)
    let CFin : Matrix (Fin (Fintype.card ρ)) (Fin q) ℚ :=
      C.reindex (Fintype.equivFin ρ) (Equiv.refl (Fin q))
    let dFin : Fin (Fintype.card ρ) → ℚ :=
      d ∘ (Fintype.equivFin ρ).symm
    xy ∈ mixed_binary_linear_projection AintFin ArealFin BFin CFin dFin ↔
      xy ∈ (ℤ^n×ℝ^p) ∧
        ∃ y : μ → ℝ,
          ∃ z : Fin q → ℤ,
            is_zero_one_vector (fun j ↦ (z j : ℝ)) ∧
              ∀ i : ρ,
                (∑ j : Fin n, (Aint i j : ℝ) * xy.1 j) +
                    (∑ j : Fin p, (Areal i j : ℝ) * xy.2 j) +
                (∑ j : μ, (B i j : ℝ) * y j) +
                    (∑ j : Fin q, (C i j : ℝ) * (z j : ℝ)) ≤
                  (d i : ℝ) := by
  -- Unfold the reindexed `Fin`-presentation before transporting the auxiliary witness.
  dsimp
  rw [mem_mixed_binary_linear_projection_iff]
  let eρ : ρ ≃ Fin (Fintype.card ρ) := Fintype.equivFin ρ
  let eμ : μ ≃ Fin (Fintype.card μ) := Fintype.equivFin μ
  constructor
  · rintro ⟨hxy_int, yFin, z, hz_binary, hineq⟩
    let y : μ → ℝ := fun j ↦ yFin (eμ j)
    refine ⟨hxy_int, y, z, hz_binary, ?_⟩
    intro i
    have hsumB :
        (∑ j : Fin (Fintype.card μ),
            (B i (eμ.symm j) : ℝ) * yFin j) =
          ∑ j : μ, (B i j : ℝ) * yFin (eμ j) := by
      -- Reindex the auxiliary sum back from `Fin (card μ)` to the original type `μ`.
      exact Fintype.sum_equiv eμ.symm
        (fun j : Fin (Fintype.card μ) ↦ (B i (eμ.symm j) : ℝ) * yFin j)
        (fun j : μ ↦ (B i j : ℝ) * yFin (eμ j))
        (fun j ↦ by simp [eρ, eμ])
    -- Evaluate the transported inequality at the corresponding original row.
    have hi := hineq (eρ i)
    simpa [eρ, eμ, y, hsumB] using hi
  · rintro ⟨hxy_int, y, z, hz_binary, hineq⟩
    let yFin : Fin (Fintype.card μ) → ℝ := fun j ↦ y (eμ.symm j)
    refine ⟨hxy_int, yFin, z, hz_binary, ?_⟩
    intro i
    have hsumB :
        (∑ j : μ, (B (eρ.symm i) j : ℝ) * y j) =
          ∑ j : Fin (Fintype.card μ),
            (B (eρ.symm i) (eμ.symm j) : ℝ) * y (eμ.symm j) := by
      -- The same transport works in the reverse direction after unpacking the inverse row index.
      exact Fintype.sum_equiv eμ
        (fun j : μ ↦ (B (eρ.symm i) j : ℝ) * y j)
        (fun j : Fin (Fintype.card μ) ↦ (B (eρ.symm i) (eμ.symm j) : ℝ) * y (eμ.symm j))
        (fun j ↦ by simp [eρ, eμ])
    -- Read the original inequality at the inverse row and rewrite it into the `Fin`-indexed form.
    have hi := hineq (eρ.symm i)
    simpa [eρ, eμ, yFin, hsumB] using hi

/-- After transporting each inactive component direction into the
active common recession cone, their finite sum is still a recession direction of the active
component. -/
private lemma sum_mem_recessionCone_of_sharedRecession
    {n p l : ℕ}
    {Q : Fin l → Set (MixedRealPoint n p)}
    {u : Fin l → MixedRealPoint n p}
    {j : Fin l}
    (hu : ∀ i : Fin l, i ≠ j → u i ∈ recessionCone ℝ (Q i))
    (hQ : ∀ i : Fin l, recessionCone ℝ (Q i) = recessionCone ℝ (Q j)) :
    Finset.sum (Finset.univ.erase j) u ∈ recessionCone ℝ (Q j) := by
  -- Transport each inactive component into the active recession cone, then sum there.
  refine Submodule.sum_mem (recessionPointedCone ℝ (Q j)) ?_
  intro i hi
  have hij : i ≠ j := by
    simpa using hi
  have hui : u i ∈ recessionCone ℝ (Q i) := hu i hij
  change u i ∈ recessionCone ℝ (Q j)
  exact hQ i ▸ hui

/-- The direct shared-recession lift inequalities hold rowwise for the
visible mixed point `xy`, auxiliary real block `y`, and binary selector `z`. -/
private def sharedRecessionLiftRowsSatisfied
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    (xy : MixedRealPoint n p)
    (y : SharedRecessionLiftAux n p l → ℝ)
    (z : Fin l → ℤ) : Prop :=
  ∀ row : SharedRecessionLiftRow (n := n) (p := p) mQ,
    (∑ j : Fin n, (sharedRecessionLiftAint (n := n) (p := p) mQ row j : ℝ) * xy.1 j) +
        (∑ j : Fin p, (sharedRecessionLiftAreal (n := n) (p := p) mQ row j : ℝ) * xy.2 j) +
      (∑ a : SharedRecessionLiftAux n p l,
        (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ row a : ℝ) * y a) +
        (∑ j : Fin l,
          (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ row j : ℝ) * (z j : ℝ)) ≤
      (sharedRecessionLiftRhs (n := n) (p := p) mQ bQ row : ℝ)

/-- A component row in the shared-recession lifted system is equivalent
to the corresponding component inequality bounded by the selector-scaled right-hand side. -/
private lemma sharedRecessionLift_componentConstraint_of_rows
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z)
    (i : Fin l)
    (t : Fin (mQ i)) :
    ((((AintQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).1) +
        (((ArealQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).2)) t ≤
      (z i : ℝ) * (bQ i t : ℝ) := by
  -- Read the component row out of the lifted system and discard the zero visible blocks.
  have hrow :=
    hineq (SharedRecessionLiftRow.component (n := n) (p := p) i t)
  have hrow' :
      (fun a : SharedRecessionLiftAux n p l ↦
          (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
            (SharedRecessionLiftRow.component (n := n) (p := p) i t) a : ℝ)) ⬝ᵥ y +
        (fun j : Fin l ↦
            (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
              (SharedRecessionLiftRow.component (n := n) (p := p) i t) j : ℝ)) ⬝ᵥ
            (fun j ↦ (z j : ℝ)) ≤
        0 := by
    have hnorm :
        (∑ a₁ : Fin l × Fin n,
            (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
              (SharedRecessionLiftRow.component (n := n) (p := p) i t) (Sum.inl a₁) : ℝ) *
              y (Sum.inl a₁)) +
          ∑ a₂ : Fin l × Fin p,
            (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
              (SharedRecessionLiftRow.component (n := n) (p := p) i t) (Sum.inr a₂) : ℝ) *
              y (Sum.inr a₂) +
          ∑ j : Fin l,
            (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
              (SharedRecessionLiftRow.component (n := n) (p := p) i t) j : ℝ) * (z j : ℝ) =
          (fun a : SharedRecessionLiftAux n p l ↦
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.component (n := n) (p := p) i t) a : ℝ)) ⬝ᵥ y +
            (fun j : Fin l ↦
                (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
                  (SharedRecessionLiftRow.component (n := n) (p := p) i t) j : ℝ)) ⬝ᵥ
                (fun j ↦ (z j : ℝ)) := by
      symm
      simpa [dotProduct, Fintype.sum_sum_type, add_assoc] using
        sharedRecessionLift_componentRow_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
          (bQ := bQ) (y := y) (z := z) (i := i) (t := t)
    have hrowSum :
        (∑ a₁ : Fin l × Fin n,
            (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
              (SharedRecessionLiftRow.component (n := n) (p := p) i t) (Sum.inl a₁) : ℝ) *
              y (Sum.inl a₁)) +
          ∑ a₂ : Fin l × Fin p,
            (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
              (SharedRecessionLiftRow.component (n := n) (p := p) i t) (Sum.inr a₂) : ℝ) *
              y (Sum.inr a₂) +
          ∑ j : Fin l,
            (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
              (SharedRecessionLiftRow.component (n := n) (p := p) i t) j : ℝ) * (z j : ℝ) ≤
          0 := by
      simpa [sharedRecessionLiftAint, sharedRecessionLiftAreal, sharedRecessionLiftRhs,
        dotProduct, Fintype.sum_sum_type, add_assoc] using hrow
    rwa [hnorm] at hrowSum
  -- Convert the packaged row back to the scalar component inequality.
  rw [sharedRecessionLift_componentRow_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
    (bQ := bQ) (y := y) (z := z) (i := i) (t := t)] at hrow'
  exact sub_nonpos.mp hrow'

/-- The `intEqLe` row forces each visible integer coordinate to be at
most the sum of its copied component coordinates. -/
private lemma sharedRecessionLift_intReconstructionLe_of_rows
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z)
    (u : Fin n) :
    xy.1 u ≤ ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
  -- Read the `intEqLe` row and remove the zero visible-real and selector blocks.
  have hrow :=
    hineq (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u)
  have hrow' :
      (fun j : Fin n ↦
          (sharedRecessionLiftAint (n := n) (p := p) mQ
            (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.1 +
        (fun a : SharedRecessionLiftAux n p l ↦
            (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
              (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y ≤
        0 := by
    have hnorm :
        ∑ j : Fin n,
            (sharedRecessionLiftAint (n := n) (p := p) mQ
              (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j : ℝ) * xy.1 j +
          (∑ a₁ : Fin l × Fin n,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) (Sum.inl a₁) : ℝ) *
                y (Sum.inl a₁) +
            ∑ a₂ : Fin l × Fin p,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) (Sum.inr a₂) : ℝ) *
                y (Sum.inr a₂)) =
          (fun j : Fin n ↦
              (sharedRecessionLiftAint (n := n) (p := p) mQ
                (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.1 +
            (fun a : SharedRecessionLiftAux n p l ↦
                (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                  (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y := by
      symm
      simpa [dotProduct, Fintype.sum_sum_type, add_assoc] using
        sharedRecessionLift_intEqLe_row_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
          (xy := xy) (y := y) (u := u)
    have hrowSum :
        ∑ j : Fin n,
            (sharedRecessionLiftAint (n := n) (p := p) mQ
              (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j : ℝ) * xy.1 j +
          (∑ a₁ : Fin l × Fin n,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) (Sum.inl a₁) : ℝ) *
                y (Sum.inl a₁) +
            ∑ a₂ : Fin l × Fin p,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) (Sum.inr a₂) : ℝ) *
                y (Sum.inr a₂)) ≤
          0 := by
      simpa [sharedRecessionLiftAreal, sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs,
        dotProduct, Fintype.sum_sum_type, add_assoc] using hrow
    rwa [hnorm] at hrowSum
  -- Convert the packaged row back to the scalar reconstruction inequality.
  rw [sharedRecessionLift_intEqLe_row_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
    (xy := xy) (y := y) (u := u)] at hrow'
  exact sub_nonpos.mp hrow'

/-- The `intEqGe` row forces the copied component coordinates to sum to
at most the visible integer coordinate. -/
private lemma sharedRecessionLift_intReconstructionGe_of_rows
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z)
    (u : Fin n) :
    ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u ≤ xy.1 u := by
  -- Read the `intEqGe` row and remove the zero visible-real and selector blocks.
  have hrow :=
    hineq (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u)
  have hrow' :
      (fun j : Fin n ↦
          (sharedRecessionLiftAint (n := n) (p := p) mQ
            (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.1 +
        (fun a : SharedRecessionLiftAux n p l ↦
            (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
              (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y ≤
        0 := by
    have hnorm :
        ∑ j : Fin n,
            (sharedRecessionLiftAint (n := n) (p := p) mQ
              (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j : ℝ) * xy.1 j +
          (∑ a₁ : Fin l × Fin n,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) (Sum.inl a₁) : ℝ) *
                y (Sum.inl a₁) +
            ∑ a₂ : Fin l × Fin p,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) (Sum.inr a₂) : ℝ) *
                y (Sum.inr a₂)) =
          (fun j : Fin n ↦
              (sharedRecessionLiftAint (n := n) (p := p) mQ
                (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.1 +
            (fun a : SharedRecessionLiftAux n p l ↦
                (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                  (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y := by
      symm
      simpa [dotProduct, Fintype.sum_sum_type, add_assoc] using
        sharedRecessionLift_intEqGe_row_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
          (xy := xy) (y := y) (u := u)
    have hrowSum :
        ∑ j : Fin n,
            (sharedRecessionLiftAint (n := n) (p := p) mQ
              (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j : ℝ) * xy.1 j +
          (∑ a₁ : Fin l × Fin n,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) (Sum.inl a₁) : ℝ) *
                y (Sum.inl a₁) +
            ∑ a₂ : Fin l × Fin p,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) (Sum.inr a₂) : ℝ) *
                y (Sum.inr a₂)) ≤
          0 := by
      simpa [sharedRecessionLiftAreal, sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs,
        dotProduct, Fintype.sum_sum_type, add_assoc] using hrow
    rwa [hnorm] at hrowSum
  -- Convert the packaged row back to the scalar reconstruction inequality.
  rw [sharedRecessionLift_intEqGe_row_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
    (xy := xy) (y := y) (u := u)] at hrow'
  linarith

/-- The `realEqLe` row forces each visible real coordinate to be at
most the sum of its copied component coordinates. -/
private lemma sharedRecessionLift_realReconstructionLe_of_rows
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z)
    (u : Fin p) :
    xy.2 u ≤ ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
  -- Read the `realEqLe` row and remove the zero visible-integer and selector blocks.
  have hrow :=
    hineq (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u)
  have hrow' :
      (fun j : Fin p ↦
          (sharedRecessionLiftAreal (n := n) (p := p) mQ
            (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.2 +
        (fun a : SharedRecessionLiftAux n p l ↦
            (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
              (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y ≤
        0 := by
    have hnorm :
        ∑ j : Fin p,
            (sharedRecessionLiftAreal (n := n) (p := p) mQ
              (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j : ℝ) * xy.2 j +
          (∑ a₁ : Fin l × Fin n,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) (Sum.inl a₁) : ℝ) *
                y (Sum.inl a₁) +
            ∑ a₂ : Fin l × Fin p,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) (Sum.inr a₂) : ℝ) *
                y (Sum.inr a₂)) =
          (fun j : Fin p ↦
              (sharedRecessionLiftAreal (n := n) (p := p) mQ
                (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.2 +
            (fun a : SharedRecessionLiftAux n p l ↦
                (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                  (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y := by
      symm
      simpa [dotProduct, Fintype.sum_sum_type, add_assoc] using
        sharedRecessionLift_realEqLe_row_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
          (xy := xy) (y := y) (u := u)
    have hrowSum :
        ∑ j : Fin p,
            (sharedRecessionLiftAreal (n := n) (p := p) mQ
              (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j : ℝ) * xy.2 j +
          (∑ a₁ : Fin l × Fin n,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) (Sum.inl a₁) : ℝ) *
                y (Sum.inl a₁) +
            ∑ a₂ : Fin l × Fin p,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) (Sum.inr a₂) : ℝ) *
                y (Sum.inr a₂)) ≤
          0 := by
      simpa [sharedRecessionLiftAint, sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs,
        dotProduct, Fintype.sum_sum_type, add_assoc] using hrow
    rwa [hnorm] at hrowSum
  -- Convert the packaged row back to the scalar reconstruction inequality.
  rw [sharedRecessionLift_realEqLe_row_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
    (xy := xy) (y := y) (u := u)] at hrow'
  exact sub_nonpos.mp hrow'

/-- The `realEqGe` row forces the copied component coordinates to sum to
at most the visible real coordinate. -/
private lemma sharedRecessionLift_realReconstructionGe_of_rows
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z)
    (u : Fin p) :
    ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u ≤ xy.2 u := by
  -- Read the `realEqGe` row and remove the zero visible-integer and selector blocks.
  have hrow :=
    hineq (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u)
  have hrow' :
      (fun j : Fin p ↦
          (sharedRecessionLiftAreal (n := n) (p := p) mQ
            (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.2 +
        (fun a : SharedRecessionLiftAux n p l ↦
            (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
              (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y ≤
        0 := by
    have hnorm :
        ∑ j : Fin p,
            (sharedRecessionLiftAreal (n := n) (p := p) mQ
              (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j : ℝ) * xy.2 j +
          (∑ a₁ : Fin l × Fin n,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) (Sum.inl a₁) : ℝ) *
                y (Sum.inl a₁) +
            ∑ a₂ : Fin l × Fin p,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) (Sum.inr a₂) : ℝ) *
                y (Sum.inr a₂)) =
          (fun j : Fin p ↦
              (sharedRecessionLiftAreal (n := n) (p := p) mQ
                (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j : ℝ)) ⬝ᵥ xy.2 +
            (fun a : SharedRecessionLiftAux n p l ↦
                (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                  (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) a : ℝ)) ⬝ᵥ y := by
      symm
      simpa [dotProduct, Fintype.sum_sum_type, add_assoc] using
        sharedRecessionLift_realEqGe_row_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
          (xy := xy) (y := y) (u := u)
    have hrowSum :
        ∑ j : Fin p,
            (sharedRecessionLiftAreal (n := n) (p := p) mQ
              (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j : ℝ) * xy.2 j +
          (∑ a₁ : Fin l × Fin n,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) (Sum.inl a₁) : ℝ) *
                y (Sum.inl a₁) +
            ∑ a₂ : Fin l × Fin p,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) (Sum.inr a₂) : ℝ) *
                y (Sum.inr a₂)) ≤
          0 := by
      simpa [sharedRecessionLiftAint, sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs,
        dotProduct, Fintype.sum_sum_type, add_assoc] using hrow
    rwa [hnorm] at hrowSum
  -- Convert the packaged row back to the scalar reconstruction inequality.
  rw [sharedRecessionLift_realEqGe_row_eval (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ)
    (xy := xy) (y := y) (u := u)] at hrow'
  linarith

/-- The selector upper and lower rows force the binary selector to have
total sum `1`. -/
private lemma sharedRecessionLift_selectorSum_eq_one_of_rows
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z) :
    ∑ i : Fin l, z i = 1 := by
  -- Read the two selector rows and normalize them to upper and lower bounds on `∑ z`.
  have hUpper :=
    hineq (SharedRecessionLiftRow.selectorUpper (n := n) (p := p) (mQ := mQ))
  have hLower :=
    hineq (SharedRecessionLiftRow.selectorLower (n := n) (p := p) (mQ := mQ))
  have hUpper' : ∑ i : Fin l, (z i : ℝ) ≤ 1 := by
    simpa [sharedRecessionLiftAint, sharedRecessionLiftAreal, sharedRecessionLiftAuxMatrix,
      sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs, dotProduct, add_assoc,
      add_left_comm, add_comm] using hUpper
  have hLower' : (1 : ℝ) ≤ ∑ i : Fin l, (z i : ℝ) := by
    have hLower'' : ∑ i : Fin l, (-1 : ℝ) * (z i : ℝ) ≤ -1 := by
      simpa [sharedRecessionLiftAint, sharedRecessionLiftAreal, sharedRecessionLiftAuxMatrix,
        sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs, dotProduct, add_assoc,
        add_left_comm, add_comm] using hLower
    have hLower''' : -(∑ i : Fin l, (z i : ℝ)) ≤ -1 := by
      simpa using hLower''
    linarith
  have hsum_real : ∑ i : Fin l, (z i : ℝ) = 1 := by
    linarith
  have hsum_int_cast : ((∑ i : Fin l, z i : ℤ) : ℝ) = 1 := by
    simpa using hsum_real
  exact_mod_cast hsum_int_cast

/-- The lifted selector rows produce a unique active component. -/
private lemma sharedRecessionLift_exists_activeSelector_of_rows
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hz_binary : is_zero_one_vector (fun i ↦ (z i : ℝ)))
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z) :
    ∃! j : Fin l, z j = 1 := by
  -- Once the selector sum is normalized, the standard binary one-hot lemma closes the claim.
  exact binary_one_hot_selector z hz_binary
    (sharedRecessionLift_selectorSum_eq_one_of_rows
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq)

/-- If selector coordinate `j` is active, the copied block `j` is a
feasible point of component `j`. -/
private lemma sharedRecessionLiftPart_mem_component_of_selector_eq_one
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z)
    {j : Fin l}
    (hj : z j = 1) :
    sharedRecessionLiftPart y j ∈
      rational_mixed_polyhedron (AintQ j) (ArealQ j) (bQ j) := by
  -- Specialize the component-row inequality at the active selector value `z j = 1`.
  rw [mem_rational_mixed_polyhedron_iff]
  intro t
  have hcomponent :=
    sharedRecessionLift_componentConstraint_of_rows
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq j t
  simpa [hj] using hcomponent

/-- If selector coordinate `i` is inactive, the copied block `i` is a
recession direction of component `i`. -/
private lemma sharedRecessionLiftPart_mem_recessionCone_of_selector_eq_zero
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    (hQ_poly_nonempty :
      ∀ i : Fin l,
        Set.Nonempty (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)))
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z)
    {i : Fin l}
    (hi : z i = 0) :
    sharedRecessionLiftPart y i ∈
      recessionCone ℝ (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)) := by
  -- The inactive selector value reduces the component inequalities to the homogeneous recession
  -- system of the same component.
  refine mem_recessionCone_of_selector_eq_zero (hP_nonempty := hQ_poly_nonempty i) ?_
  intro t
  have hcomponent :=
    sharedRecessionLift_componentConstraint_of_rows
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq i t
  simpa [hi] using hcomponent

/-- The reconstruction rows force the visible mixed point to equal the
sum of the copied component blocks. -/
private lemma sharedRecessionLift_visibleEq_sumParts_of_rows
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z) :
    xy = ∑ i : Fin l, sharedRecessionLiftPart y i := by
  apply Prod.ext
  · funext u
    have hLe : xy.1 u ≤ ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u :=
      sharedRecessionLift_intReconstructionLe_of_rows
        (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq u
    have hGe : ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u ≤ xy.1 u :=
      sharedRecessionLift_intReconstructionGe_of_rows
        (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq u
    have hsum_fst :
        (∑ i : Fin l, sharedRecessionLiftPart y i).1 u =
          ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
      simpa using
        congrArg (fun f : Fin n → ℝ ↦ f u)
          (Prod.fst_sum (s := Finset.univ) (f := fun i : Fin l ↦ sharedRecessionLiftPart y i))
    rw [hsum_fst]
    exact le_antisymm hLe hGe
  · funext u
    have hLe : xy.2 u ≤ ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u :=
      sharedRecessionLift_realReconstructionLe_of_rows
        (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq u
    have hGe : ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u ≤ xy.2 u :=
      sharedRecessionLift_realReconstructionGe_of_rows
        (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq u
    have hsum_snd :
        (∑ i : Fin l, sharedRecessionLiftPart y i).2 u =
          ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
      simpa using
        congrArg (fun f : Fin p → ℝ ↦ f u)
          (Prod.snd_sum (s := Finset.univ) (f := fun i : Fin l ↦ sharedRecessionLiftPart y i))
    rw [hsum_snd]
    exact le_antisymm hLe hGe

/-- Once one selector coordinate is active, the visible mixed point
already belongs to that active mixed-integer component. -/
private lemma sharedRecessionLift_mem_mixedIntegerPoints_of_activeSelector
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    (hQ_poly_nonempty :
      ∀ i : Fin l,
        Set.Nonempty (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)))
    (hQ_recession :
      ∀ i j : Fin l,
        recessionCone ℝ (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)) =
          recessionCone ℝ (rational_mixed_polyhedron (AintQ j) (ArealQ j) (bQ j)))
    {xy : MixedRealPoint n p}
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hxy_int : xy ∈ (ℤ^n×ℝ^p))
    (hz_binary : is_zero_one_vector (fun i ↦ (z i : ℝ)))
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z)
    {j : Fin l}
    (hj : z j = 1) :
    xy ∈ mixed_integer_points (rational_mixed_polyhedron (AintQ j) (ArealQ j) (bQ j)) := by
  -- The active copied block is feasible in component `j`, while every inactive block is a common
  -- recession direction, so the reconstructed visible point lies in the same component.
  refine (mem_mixed_integer_points_iff).2 ⟨?_, hxy_int⟩
  have hsum :
      ∑ i : Fin l, z i = 1 :=
    sharedRecessionLift_selectorSum_eq_one_of_rows
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq
  have hactive_mem :
      sharedRecessionLiftPart y j ∈
        rational_mixed_polyhedron (AintQ j) (ArealQ j) (bQ j) :=
    sharedRecessionLiftPart_mem_component_of_selector_eq_one
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq hj
  have hinactive :
      ∀ i : Fin l, i ≠ j →
        sharedRecessionLiftPart y i ∈
          recessionCone ℝ (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)) := by
    intro i hij
    have hi : z i = 0 :=
      binarySelector_eq_zero_of_ne_active hz_binary hsum hj hij
    exact
      sharedRecessionLiftPart_mem_recessionCone_of_selector_eq_zero
        (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ)
        (hQ_poly_nonempty := hQ_poly_nonempty) hineq hi
  have hsum_mem :
      Finset.sum (Finset.univ.erase j) (fun i : Fin l ↦ sharedRecessionLiftPart y i) ∈
        recessionCone ℝ (rational_mixed_polyhedron (AintQ j) (ArealQ j) (bQ j)) :=
    sum_mem_recessionCone_of_sharedRecession
      (Q := fun i : Fin l ↦ rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i))
      (u := fun i : Fin l ↦ sharedRecessionLiftPart y i)
      (j := j) hinactive (fun i ↦ hQ_recession i j)
  have hsplit :
      sharedRecessionLiftPart y j +
          Finset.sum (Finset.univ.erase j) (fun i : Fin l ↦ sharedRecessionLiftPart y i) =
        ∑ i : Fin l, sharedRecessionLiftPart y i := by
    simpa [add_comm] using
      (Finset.sum_erase_add (s := Finset.univ)
        (f := fun i : Fin l ↦ sharedRecessionLiftPart y i) (by simp : j ∈ Finset.univ))
  have hxy_eq :
      xy =
        sharedRecessionLiftPart y j +
          Finset.sum (Finset.univ.erase j) (fun i : Fin l ↦ sharedRecessionLiftPart y i) := by
    -- Rewrite the visible point through the packaged reconstruction equality and then split off
    -- the active component from the full finite sum.
    calc
      xy = ∑ i : Fin l, sharedRecessionLiftPart y i :=
        sharedRecessionLift_visibleEq_sumParts_of_rows
          (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hineq
      _ = sharedRecessionLiftPart y j +
            Finset.sum (Finset.univ.erase j) (fun i : Fin l ↦ sharedRecessionLiftPart y i) := by
            symm
            exact hsplit
  rw [hxy_eq]
  simpa [one_smul] using
    (mem_recessionCone_iff.mp hsum_mem) hactive_mem 1 zero_le_one

/-- The direct shared-recession lift uses one finite row type after
reindexing the abstract row family by `Fin`. -/
private abbrev sharedRecessionLiftRowFin
    {n p l : ℕ} (mQ : Fin l → ℕ) : Type :=
  Fin (Fintype.card (SharedRecessionLiftRow (n := n) (p := p) mQ))

/-- The direct shared-recession lift uses one finite auxiliary type
after reindexing the copied mixed variables by `Fin`. -/
private abbrev sharedRecessionLiftAuxFin
    (n p l : ℕ) : Type :=
  Fin (Fintype.card (SharedRecessionLiftAux n p l))

/-- The visible integer block of the direct shared-recession lift after
reindexing rows by `Fin`. -/
private noncomputable def sharedRecessionLiftAintFin
    {n p l : ℕ} (mQ : Fin l → ℕ) :
    Matrix (sharedRecessionLiftRowFin (n := n) (p := p) mQ) (Fin n) ℚ :=
  (sharedRecessionLiftAint (n := n) (p := p) mQ).reindex
    (Fintype.equivFin _) (Equiv.refl _)

/-- The visible real block of the direct shared-recession lift after
reindexing rows by `Fin`. -/
private noncomputable def sharedRecessionLiftArealFin
    {n p l : ℕ} (mQ : Fin l → ℕ) :
    Matrix (sharedRecessionLiftRowFin (n := n) (p := p) mQ) (Fin p) ℚ :=
  (sharedRecessionLiftAreal (n := n) (p := p) mQ).reindex
    (Fintype.equivFin _) (Equiv.refl _)

/-- The copied auxiliary mixed block of the direct shared-recession
lift after reindexing rows and columns by `Fin`. -/
private noncomputable def sharedRecessionLiftAuxMatrixFin
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ) :
    Matrix (sharedRecessionLiftRowFin (n := n) (p := p) mQ)
      (sharedRecessionLiftAuxFin n p l) ℚ :=
  (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ).reindex
    (Fintype.equivFin _) (Fintype.equivFin _)

/-- The selector block of the direct shared-recession lift after
reindexing the row type by `Fin`. -/
private noncomputable def sharedRecessionLiftSelectorMatrixFin
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ) :
    Matrix (sharedRecessionLiftRowFin (n := n) (p := p) mQ) (Fin l) ℚ :=
  (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ).reindex
    (Fintype.equivFin _) (Equiv.refl _)

/-- The direct shared-recession lift right-hand side after reindexing
the row family by `Fin`. -/
private noncomputable def sharedRecessionLiftRhsFin
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ) :
    sharedRecessionLiftRowFin (n := n) (p := p) mQ → ℚ :=
  sharedRecessionLiftRhs (n := n) (p := p) mQ bQ ∘ (Fintype.equivFin _).symm

/-- The `Fin`-indexed direct shared-recession lift packages the same
mixed-binary projection as the abstract row and auxiliary families. -/
private noncomputable def sharedRecessionLiftProjectionFin
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ) :
    Set (MixedRealPoint n p) :=
  mixed_binary_linear_projection
    (sharedRecessionLiftAintFin (n := n) (p := p) mQ)
    (sharedRecessionLiftArealFin (n := n) (p := p) mQ)
    (sharedRecessionLiftAuxMatrixFin (n := n) (p := p) (l := l) mQ AintQ ArealQ)
    (sharedRecessionLiftSelectorMatrixFin (n := n) (p := p) (l := l) mQ bQ)
    (sharedRecessionLiftRhsFin (n := n) (p := p) (l := l) mQ bQ)

/-- The direct shared-recession lift has the same projection whether its
row and auxiliary types are kept abstract or reindexed by `Fin`. -/
private lemma mem_sharedRecessionLiftProjection_iff
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p} :
    xy ∈ sharedRecessionLiftProjectionFin
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ ↔
      xy ∈ (ℤ^n×ℝ^p) ∧
        ∃ y : SharedRecessionLiftAux n p l → ℝ,
          ∃ z : Fin l → ℤ,
            is_zero_one_vector (fun j ↦ (z j : ℝ)) ∧
              sharedRecessionLiftRowsSatisfied
                (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z := by
  -- Route correction: keep the shared-recession construction, but factor the reindex transport
  -- into one bridge lemma instead of re-elaborating it inside the closing theorem.
  simpa [sharedRecessionLiftProjectionFin, sharedRecessionLiftAintFin, sharedRecessionLiftArealFin,
    sharedRecessionLiftAuxMatrixFin, sharedRecessionLiftSelectorMatrixFin,
    sharedRecessionLiftRhsFin, sharedRecessionLiftRowsSatisfied] using
    (mem_mixed_binary_linear_projection_rowAux_reindex_iff
      (Aint := sharedRecessionLiftAint (n := n) (p := p) mQ)
      (Areal := sharedRecessionLiftAreal (n := n) (p := p) mQ)
      (B := sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ)
      (C := sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ)
      (d := sharedRecessionLiftRhs (n := n) (p := p) mQ bQ)
      (xy := xy))

/-- A point from one explicit mixed-integer component yields the direct
shared-recession lifted witness for the full finite union. -/
private lemma sharedRecessionLiftWitness_of_mem_component
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    {xy : MixedRealPoint n p}
    (hxy :
      xy ∈ ⋃ i : Fin l, mixed_integer_points (rational_mixed_polyhedron (AintQ i) (ArealQ i)
        (bQ i))) :
    xy ∈ sharedRecessionLiftProjectionFin
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ := by
  rw [mem_sharedRecessionLiftProjection_iff
    (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ)]
  rw [Set.mem_iUnion] at hxy
  rcases hxy with ⟨j, hj⟩
  rcases (mem_mixed_integer_points_iff).1 hj with ⟨hxy_poly, hxy_int⟩
  let y : SharedRecessionLiftAux n p l → ℝ := fun a ↦
    match a with
    | Sum.inl ij => if ij.1 = j then xy.1 ij.2 else 0
    | Sum.inr ij => if ij.1 = j then xy.2 ij.2 else 0
  refine ⟨hxy_int, y, one_hot_integer_vector j, one_hot_integer_vector_is_zero_one_vector j, ?_⟩
  intro row
  cases row with
  | component i t =>
      by_cases hij : i = j
      · subst i
        have hrow_eq :
            (∑ j' : Fin n,
                (sharedRecessionLiftAint (n := n) (p := p) mQ
                  (SharedRecessionLiftRow.component (n := n) (p := p) j t) j' : ℝ) * xy.1 j') +
              (∑ j' : Fin p,
                (sharedRecessionLiftAreal (n := n) (p := p) mQ
                  (SharedRecessionLiftRow.component (n := n) (p := p) j t) j' : ℝ) * xy.2 j') +
              (∑ a : SharedRecessionLiftAux n p l,
                (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                  (SharedRecessionLiftRow.component (n := n) (p := p) j t) a : ℝ) * y a) +
              (∑ j' : Fin l,
                (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
                  (SharedRecessionLiftRow.component (n := n) (p := p) j t) j' : ℝ) *
                    (one_hot_integer_vector j j' : ℝ)) =
              ((((AintQ j).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y j).1) +
                  (((ArealQ j).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y j).2)) t -
                (one_hot_integer_vector j j : ℝ) * (bQ j t : ℝ) := by
          simpa [sharedRecessionLiftAint, sharedRecessionLiftAreal, sharedRecessionLiftRhs,
            dotProduct, Fintype.sum_sum_type, add_assoc] using
            (sharedRecessionLift_componentRow_eval
              (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) (y := y)
              (z := one_hot_integer_vector j) (i := j) (t := t))
        rw [hrow_eq]
        have hyj :
            sharedRecessionLiftPart y j = xy := by
          apply Prod.ext
          · funext u
            simp [y, sharedRecessionLiftPart]
          · funext u
            simp [y, sharedRecessionLiftPart]
        have hrowj := (mem_rational_mixed_polyhedron_iff.mp hxy_poly) t
        simpa [hyj, one_hot_integer_vector, sharedRecessionLiftRhs]
          using hrowj
      · have hrow_eq :
            (∑ j' : Fin n,
                (sharedRecessionLiftAint (n := n) (p := p) mQ
                  (SharedRecessionLiftRow.component (n := n) (p := p) i t) j' : ℝ) * xy.1 j') +
              (∑ j' : Fin p,
                (sharedRecessionLiftAreal (n := n) (p := p) mQ
                  (SharedRecessionLiftRow.component (n := n) (p := p) i t) j' : ℝ) * xy.2 j') +
              (∑ a : SharedRecessionLiftAux n p l,
                (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                  (SharedRecessionLiftRow.component (n := n) (p := p) i t) a : ℝ) * y a) +
              (∑ j' : Fin l,
                (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
                  (SharedRecessionLiftRow.component (n := n) (p := p) i t) j' : ℝ) *
                    (one_hot_integer_vector j j' : ℝ)) =
              ((((AintQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).1) +
                  (((ArealQ i).map (Rat.castHom ℝ)) *ᵥ (sharedRecessionLiftPart y i).2)) t -
                (one_hot_integer_vector j i : ℝ) * (bQ i t : ℝ) := by
          simpa [sharedRecessionLiftAint, sharedRecessionLiftAreal, sharedRecessionLiftRhs,
            dotProduct, Fintype.sum_sum_type, add_assoc] using
            (sharedRecessionLift_componentRow_eval
              (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) (y := y)
              (z := one_hot_integer_vector j) (i := i) (t := t))
        rw [hrow_eq]
        have hyi_zero :
            sharedRecessionLiftPart y i = 0 := by
          apply Prod.ext
          · funext u
            simp [y, sharedRecessionLiftPart, hij]
          · funext u
            simp [y, sharedRecessionLiftPart, hij]
        simpa [hyi_zero, one_hot_integer_vector, hij, sharedRecessionLiftRhs]
  | intEqLe u =>
      have hrow_eq :
          (∑ j' : Fin n,
              (sharedRecessionLiftAint (n := n) (p := p) mQ
                (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j' : ℝ) * xy.1 j') +
            (∑ j' : Fin p,
              (sharedRecessionLiftAreal (n := n) (p := p) mQ
                (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j' : ℝ) * xy.2 j') +
            (∑ a : SharedRecessionLiftAux n p l,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) a : ℝ) * y a) +
            (∑ j' : Fin l,
              (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
                (SharedRecessionLiftRow.intEqLe (n := n) (p := p) u) j' : ℝ) *
                  (one_hot_integer_vector j j' : ℝ)) =
            xy.1 u - ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
        simpa [sharedRecessionLiftAreal, sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs,
          dotProduct, Fintype.sum_sum_type, add_assoc] using
          (sharedRecessionLift_intEqLe_row_eval
            (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (xy := xy) (y := y) (u := u))
      rw [hrow_eq]
      have hsum :
          ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u = xy.1 u := by
        rw [Finset.sum_eq_single j]
        · simp [y, sharedRecessionLiftPart]
        · intro i _ hij
          simp [y, sharedRecessionLiftPart, hij]
        · simp
      simpa [sharedRecessionLiftRhs, hsum]
  | intEqGe u =>
      have hrow_eq :
          (∑ j' : Fin n,
              (sharedRecessionLiftAint (n := n) (p := p) mQ
                (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j' : ℝ) * xy.1 j') +
            (∑ j' : Fin p,
              (sharedRecessionLiftAreal (n := n) (p := p) mQ
                (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j' : ℝ) * xy.2 j') +
            (∑ a : SharedRecessionLiftAux n p l,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) a : ℝ) * y a) +
            (∑ j' : Fin l,
              (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
                (SharedRecessionLiftRow.intEqGe (n := n) (p := p) u) j' : ℝ) *
                  (one_hot_integer_vector j j' : ℝ)) =
            -xy.1 u + ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u := by
        simpa [sharedRecessionLiftAreal, sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs,
          dotProduct, Fintype.sum_sum_type, add_assoc] using
          (sharedRecessionLift_intEqGe_row_eval
            (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (xy := xy) (y := y) (u := u))
      rw [hrow_eq]
      have hsum :
          ∑ i : Fin l, (sharedRecessionLiftPart y i).1 u = xy.1 u := by
        rw [Finset.sum_eq_single j]
        · simp [y, sharedRecessionLiftPart]
        · intro i _ hij
          simp [y, sharedRecessionLiftPart, hij]
        · simp
      simpa [sharedRecessionLiftRhs, hsum]
  | realEqLe u =>
      have hrow_eq :
          (∑ j' : Fin n,
              (sharedRecessionLiftAint (n := n) (p := p) mQ
                (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j' : ℝ) * xy.1 j') +
            (∑ j' : Fin p,
              (sharedRecessionLiftAreal (n := n) (p := p) mQ
                (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j' : ℝ) * xy.2 j') +
            (∑ a : SharedRecessionLiftAux n p l,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) a : ℝ) * y a) +
            (∑ j' : Fin l,
              (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
                (SharedRecessionLiftRow.realEqLe (n := n) (p := p) u) j' : ℝ) *
                  (one_hot_integer_vector j j' : ℝ)) =
            xy.2 u - ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
        simpa [sharedRecessionLiftAint, sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs,
          dotProduct, Fintype.sum_sum_type, add_assoc] using
          (sharedRecessionLift_realEqLe_row_eval
            (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (xy := xy) (y := y) (u := u))
      rw [hrow_eq]
      have hsum :
          ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u = xy.2 u := by
        rw [Finset.sum_eq_single j]
        · simp [y, sharedRecessionLiftPart]
        · intro i _ hij
          simp [y, sharedRecessionLiftPart, hij]
        · simp
      simpa [sharedRecessionLiftRhs, hsum]
  | realEqGe u =>
      have hrow_eq :
          (∑ j' : Fin n,
              (sharedRecessionLiftAint (n := n) (p := p) mQ
                (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j' : ℝ) * xy.1 j') +
            (∑ j' : Fin p,
              (sharedRecessionLiftAreal (n := n) (p := p) mQ
                (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j' : ℝ) * xy.2 j') +
            (∑ a : SharedRecessionLiftAux n p l,
              (sharedRecessionLiftAuxMatrix (n := n) (p := p) mQ AintQ ArealQ
                (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) a : ℝ) * y a) +
            (∑ j' : Fin l,
              (sharedRecessionLiftSelectorMatrix (n := n) (p := p) mQ bQ
                (SharedRecessionLiftRow.realEqGe (n := n) (p := p) u) j' : ℝ) *
                  (one_hot_integer_vector j j' : ℝ)) =
            -xy.2 u + ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u := by
        simpa [sharedRecessionLiftAint, sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs,
          dotProduct, Fintype.sum_sum_type, add_assoc] using
          (sharedRecessionLift_realEqGe_row_eval
            (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (xy := xy) (y := y) (u := u))
      rw [hrow_eq]
      have hsum :
          ∑ i : Fin l, (sharedRecessionLiftPart y i).2 u = xy.2 u := by
        rw [Finset.sum_eq_single j]
        · simp [y, sharedRecessionLiftPart]
        · intro i _ hij
          simp [y, sharedRecessionLiftPart, hij]
        · simp
      simpa [sharedRecessionLiftRhs, hsum]
  | selectorUpper =>
      have hsum_real : ∑ i : Fin l, (one_hot_integer_vector j i : ℝ) = 1 := by
        exact_mod_cast sum_one_hot_integer_vector (j := j)
      simpa [sharedRecessionLiftAint, sharedRecessionLiftAreal, sharedRecessionLiftAuxMatrix,
        sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs, dotProduct, add_assoc,
        add_left_comm, add_comm, hsum_real]
  | selectorLower =>
      have hsum_real : ∑ i : Fin l, (one_hot_integer_vector j i : ℝ) = 1 := by
        exact_mod_cast sum_one_hot_integer_vector (j := j)
      simpa [sharedRecessionLiftAint, sharedRecessionLiftAreal, sharedRecessionLiftAuxMatrix,
        sharedRecessionLiftSelectorMatrix, sharedRecessionLiftRhs, dotProduct, add_assoc,
        add_left_comm, add_comm, hsum_real]

/-- Any witness for the direct shared-recession lifted system recovers
membership in one explicit mixed-integer component of the finite union. -/
private lemma mem_iUnion_of_mem_sharedRecessionLiftWitness
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    (hQ_poly_nonempty :
      ∀ i : Fin l,
        Set.Nonempty (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)))
    (hQ_recession :
      ∀ i j : Fin l,
        recessionCone ℝ (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)) =
          recessionCone ℝ (rational_mixed_polyhedron (AintQ j) (ArealQ j) (bQ j)))
    {xy : MixedRealPoint n p}
    (hxy_int : xy ∈ (ℤ^n×ℝ^p))
    {y : SharedRecessionLiftAux n p l → ℝ}
    {z : Fin l → ℤ}
    (hz_binary : is_zero_one_vector (fun i ↦ (z i : ℝ)))
    (hineq : sharedRecessionLiftRowsSatisfied
      (n := n) (p := p) (l := l) mQ AintQ ArealQ bQ xy y z) :
    xy ∈ ⋃ i : Fin l, mixed_integer_points (rational_mixed_polyhedron (AintQ i) (ArealQ i)
      (bQ i)) := by
  obtain ⟨j, hj, _⟩ :=
    sharedRecessionLift_exists_activeSelector_of_rows
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ)
      hz_binary hineq
  -- The unique active selector identifies the component containing the visible mixed point.
  rw [Set.mem_iUnion]
  exact ⟨j,
    sharedRecessionLift_mem_mixedIntegerPoints_of_activeSelector
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ)
      (hQ_poly_nonempty := hQ_poly_nonempty) (hQ_recession := hQ_recession)
      hxy_int hz_binary hineq hj⟩

/-- The union of the mixed-integer slices of a nonempty finite family of
nonempty rational mixed polyhedra with a common ambient recession cone is
mixed-binary linear representable. -/
theorem mixedBinaryRepresentable_iUnion_of_sharedRecession
    {n p l : ℕ}
    (mQ : Fin l → ℕ)
    (AintQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin n) ℚ)
    (ArealQ : ∀ i : Fin l, Matrix (Fin (mQ i)) (Fin p) ℚ)
    (bQ : ∀ i : Fin l, Fin (mQ i) → ℚ)
    (hl_pos : 0 < l)
    (hQ_poly_nonempty :
      ∀ i : Fin l,
        Set.Nonempty (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)))
    (hQ_recession :
      ∀ i j : Fin l,
        recessionCone ℝ (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)) =
          recessionCone ℝ (rational_mixed_polyhedron (AintQ j) (ArealQ j) (bQ j))) :
    is_mixed_binary_linear_representable
      (⋃ i : Fin l, mixed_integer_points
        (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i))) := by
  have _ := hl_pos
  refine ⟨Fintype.card (SharedRecessionLiftRow (n := n) (p := p) mQ),
    Fintype.card (SharedRecessionLiftAux n p l), l,
    sharedRecessionLiftAintFin (n := n) (p := p) mQ,
    sharedRecessionLiftArealFin (n := n) (p := p) mQ,
    sharedRecessionLiftAuxMatrixFin (n := n) (p := p) (l := l) mQ AintQ ArealQ,
    sharedRecessionLiftSelectorMatrixFin (n := n) (p := p) (l := l) mQ bQ,
    sharedRecessionLiftRhsFin (n := n) (p := p) (l := l) mQ bQ, ?_⟩
  ext xy
  constructor
  · intro hxy
    -- Package the forward direction as one named shared-lift witness lemma.
    exact sharedRecessionLiftWitness_of_mem_component
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) hxy
  · intro hxy
    -- Unpack the reindexed projection witness once, then recover the active component.
    have hxy' :=
      (mem_sharedRecessionLiftProjection_iff
        (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ) (xy := xy)).1 hxy
    rcases hxy' with ⟨hxy_int, y, z, hz_binary, hineq⟩
    exact mem_iUnion_of_mem_sharedRecessionLiftWitness
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ)
      (hQ_poly_nonempty := hQ_poly_nonempty) (hQ_recession := hQ_recession)
      hxy_int hz_binary hineq

/-- A nonempty subset of the mixed lattice is mixed-binary linear representable exactly when
it is a finite union of nonempty mixed-integer slices of rational mixed polyhedra with the
same ambient recession cone. -/
theorem mixed_binary_linear_representable_iff_union_shared_recession
    {n p : ℕ} (S : Set (MixedRealPoint n p))
    (hS_mixed : S ⊆ (ℤ^n×ℝ^p))
    (hS_nonempty : Set.Nonempty S) :
    is_mixed_binary_linear_representable S ↔
      ∃ k : ℕ,
        ∃ P : Fin k → Set (MixedRealPoint n p),
          (∀ i : Fin k, is_rational_mixed_polyhedron (P i)) ∧
          (∀ i : Fin k, Set.Nonempty (mixed_integer_points (P i))) ∧
              (S = ⋃ i : Fin k, mixed_integer_points (P i)) ∧
                ∀ i j : Fin k,
                  recessionCone ℝ (P i) =
                    recessionCone ℝ (P j) := by
  constructor
  · rintro ⟨r, m, q, Aint, Areal, B, C, d, rfl⟩
    obtain ⟨t, AprojInt, AprojReal, bproj, hbproj⟩ :=
      existsCommonAssignmentSlicePolyhedra Aint Areal B C d
    classical
    let k0 : ℕ := Fintype.card (Fin q → Bool)
    let e0 : (Fin q → Bool) ≃ Fin k0 := Fintype.equivFin (Fin q → Bool)
    let Q0 : Fin k0 → Set (MixedRealPoint n p) := fun i ↦
      rational_mixed_polyhedron AprojInt AprojReal (bproj (e0.symm i))
    have hUnionQ0 :
        mixed_binary_linear_projection Aint Areal B C d =
          ⋃ i : Fin k0, mixed_integer_points (Q0 i) := by
      ext xy
      constructor
      · intro hxy
        rw [mixed_binary_linear_projection_eq_iUnion_assignment_slices] at hxy
        rw [Set.mem_iUnion] at hxy
        rcases hxy with ⟨β, hβ⟩
        exact Set.mem_iUnion.2 ⟨e0 β, by simpa [Q0, hbproj β] using hβ⟩
      · intro hxy
        rw [mixed_binary_linear_projection_eq_iUnion_assignment_slices]
        rw [Set.mem_iUnion] at hxy
        rcases hxy with ⟨i, hi⟩
        exact Set.mem_iUnion.2 ⟨e0.symm i, by simpa [Q0, hbproj (e0.symm i)] using hi⟩
    have hUnion_nonempty :
        Set.Nonempty (⋃ i : Fin k0, mixed_integer_points (Q0 i)) := by
      simpa [hUnionQ0] using hS_nonempty
    obtain ⟨i0, hi0_nonempty⟩ :=
      Set.nonempty_iUnion.mp hUnion_nonempty
    let P : Fin k0 → Set (MixedRealPoint n p) := fun i ↦
      if h : Set.Nonempty (mixed_integer_points (Q0 i)) then Q0 i else Q0 i0
    refine ⟨k0, P, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : Set.Nonempty (mixed_integer_points (Q0 i))
      · simp [P, hi, Q0]
        exact rational_mixed_polyhedron_is_rational
          (A := AprojInt) (G := AprojReal) (b := bproj (e0.symm i))
      · simp [P, hi, Q0]
        exact rational_mixed_polyhedron_is_rational
          (A := AprojInt) (G := AprojReal) (b := bproj (e0.symm i0))
    · intro i
      dsimp [P]
      by_cases hi : Set.Nonempty (mixed_integer_points (Q0 i))
      · simpa [hi] using hi
      · simpa [hi] using hi0_nonempty
    · ext xy
      constructor
      · intro hxy
        rw [hUnionQ0] at hxy
        rw [Set.mem_iUnion] at hxy
        rcases hxy with ⟨i, hi⟩
        have hi_nonempty : Set.Nonempty (mixed_integer_points (Q0 i)) := ⟨xy, hi⟩
        rw [Set.mem_iUnion]
        exact ⟨i, by simpa [P, hi_nonempty] using hi⟩
      · intro hxy
        rw [Set.mem_iUnion] at hxy
        rcases hxy with ⟨i, hi⟩
        by_cases hi_nonempty : Set.Nonempty (mixed_integer_points (Q0 i))
        · rw [hUnionQ0]
          rw [Set.mem_iUnion]
          exact ⟨i, by simpa [P, hi_nonempty] using hi⟩
        · rw [hUnionQ0]
          rw [Set.mem_iUnion]
          exact ⟨i0, by simpa [P, hi_nonempty] using hi⟩
    · intro i j
      have hPi_nonempty : Set.Nonempty (P i) := by
        exact nonempty_of_mixed_integer_points_nonempty (by
          dsimp [P]
          by_cases hi : Set.Nonempty (mixed_integer_points (Q0 i))
          · simpa [hi] using hi
          · simpa [hi] using hi0_nonempty)
      have hPj_nonempty : Set.Nonempty (P j) := by
        exact nonempty_of_mixed_integer_points_nonempty (by
          dsimp [P]
          by_cases hj : Set.Nonempty (mixed_integer_points (Q0 j))
          · simpa [hj] using hj
          · simpa [hj] using hi0_nonempty)
      dsimp [P, Q0]
      by_cases hi : Set.Nonempty (mixed_integer_points
        (rational_mixed_polyhedron AprojInt AprojReal (bproj (e0.symm i))))
      · have hPi_nonempty' :
            Set.Nonempty (rational_mixed_polyhedron AprojInt AprojReal (bproj (e0.symm i))) :=
          nonempty_of_mixed_integer_points_nonempty hi
        by_cases hj : Set.Nonempty (mixed_integer_points
          (rational_mixed_polyhedron AprojInt AprojReal (bproj (e0.symm j))))
        · simpa [hi, hj] using
            (recessionCone_rationalMixedPolyhedron_eq_of_rhs_of_nonempty
              (A := AprojInt) (G := AprojReal)
              (b := bproj (e0.symm i)) (b' := bproj (e0.symm j))
              hPi_nonempty' (nonempty_of_mixed_integer_points_nonempty hj))
        · simpa [hi, hj] using
            (recessionCone_rationalMixedPolyhedron_eq_of_rhs_of_nonempty
              (A := AprojInt) (G := AprojReal)
              (b := bproj (e0.symm i)) (b' := bproj (e0.symm i0))
              hPi_nonempty' (nonempty_of_mixed_integer_points_nonempty hi0_nonempty))
      · by_cases hj : Set.Nonempty (mixed_integer_points
          (rational_mixed_polyhedron AprojInt AprojReal (bproj (e0.symm j))))
        · simpa [hi, hj] using
            (recessionCone_rationalMixedPolyhedron_eq_of_rhs_of_nonempty
              (A := AprojInt) (G := AprojReal)
              (b := bproj (e0.symm i0)) (b' := bproj (e0.symm j))
              (nonempty_of_mixed_integer_points_nonempty hi0_nonempty)
              (nonempty_of_mixed_integer_points_nonempty hj))
        · simpa [hi, hj] using
            (recessionCone_rationalMixedPolyhedron_eq_of_rhs_of_nonempty
              (A := AprojInt) (G := AprojReal)
              (b := bproj (e0.symm i0)) (b' := bproj (e0.symm i0))
              (nonempty_of_mixed_integer_points_nonempty hi0_nonempty)
              (nonempty_of_mixed_integer_points_nonempty hi0_nonempty))
  · rintro ⟨k, P, hP_rational, hP_nonempty, hP_eq, hP_recession⟩
    have hS_nonempty_union :
        Set.Nonempty (⋃ i : Fin k, mixed_integer_points (P i)) := by
      simpa [hP_eq] using hS_nonempty
    obtain ⟨i, _⟩ :=
      Set.nonempty_iUnion.mp hS_nonempty_union
    have hk_pos : 0 < k := by
      simpa using Fintype.card_pos_iff.mpr ⟨i⟩
    rcases existsExplicitPresentation_of_rationalMixedPolyhedronFamily P hP_rational with
      ⟨mQ, AintQ, ArealQ, bQ, hQ_eq⟩
    have hQ_poly_nonempty :
        ∀ i : Fin k,
          Set.Nonempty (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)) :=
      nonemptyExplicitPresentation_of_nonemptyMixedIntegerFamily hQ_eq hP_nonempty
    have hQ_recession :
        ∀ i j : Fin k,
          recessionCone ℝ (rational_mixed_polyhedron (AintQ i) (ArealQ i) (bQ i)) =
            recessionCone ℝ (rational_mixed_polyhedron (AintQ j) (ArealQ j) (bQ j)) :=
      recessionCone_eq_of_explicitPresentationFamily hQ_eq hP_recession
    simpa [hP_eq, hQ_eq] using
      mixedBinaryRepresentable_iUnion_of_sharedRecession
      (mQ := mQ) (AintQ := AintQ) (ArealQ := ArealQ) (bQ := bQ)
      hk_pos hQ_poly_nonempty hQ_recession
