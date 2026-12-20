/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fourth-order tensors

`Tensor4` represents real fourth-order tensors as arrays of four finite indices.
Contraction of a rank-one tensor against four vectors factors as the product of
the four corresponding Euclidean inner products. Flattening into nested
`PiLp 2` spaces gives the Frobenius norm and expresses contraction as an inner
product with a flattened rank-one tensor.

Fourth tensor powers of a linearly independent family are linearly independent.
Symmetry under all permutations of the four indices is equivalent to invariance
under the three adjacent transpositions.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*,
  Chapter 6.
-/

public section

noncomputable section

open scoped BigOperators

/-- A real fourth-order tensor is a coordinate array `V i j k l` with four indices in `Fin n`. -/
abbrev Tensor4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

section

variable {n : ℕ}

namespace Tensor4

/-- The Hilbert space of fourth-order tensor coordinates, with four nested `PiLp 2` layers. -/
abbrev Flattened (n : ℕ) :=
  PiLp 2 fun _ : Fin n ↦ PiLp 2 fun _ : Fin n ↦ PiLp 2 fun _ : Fin n ↦ PiLp 2 fun _ : Fin n ↦ ℝ

/-- The rank-one fourth-order tensor `u ⊗ v ⊗ w ⊗ x` with entries
`u i * v j * w k * x l`. -/
@[expose] def rankOne (u v w x : EuclideanSpace ℝ (Fin n)) : _root_.Tensor4 n :=
  fun i j k l ↦ u i * v j * w k * x l

scoped[Tensor4] notation:max "⟪" u ", " v ", " w ", " x "⟫₄" => rankOne u v w x

open scoped Tensor4

/-- Unfolding `⟪u, v, w, x⟫₄` gives the component formula
`u i * v j * w k * x l`. -/
@[simp] theorem rankOne_apply (u v w x : EuclideanSpace ℝ (Fin n)) (i j k l : Fin n) :
    (⟪u, v, w, x⟫₄) i j k l = u i * v j * w k * x l := rfl

/-- The scalar contraction of a fourth-order tensor against four vectors
`∑ i j k l, V i j k l * u i * v j * w k * x l`. -/
@[expose] def apply (V : _root_.Tensor4 n) (u v w x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, V i j k l * u i * v j * w k * x l

/-- Unfolding `Tensor4.apply` gives the coordinate contraction formula. -/
theorem apply_eq (V : _root_.Tensor4 n) (u v w x : EuclideanSpace ℝ (Fin n)) :
    V.apply u v w x = ∑ i, ∑ j, ∑ k, ∑ l, V i j k l * u i * v j * w k * x l := rfl

/-- Contracting a rank-one tensor against four vectors gives the corresponding product of
Euclidean inner products. -/
theorem apply_rankOne
    (u v w x a b c d : EuclideanSpace ℝ (Fin n)) :
    (⟪u, v, w, x⟫₄).apply a b c d =
      inner ℝ u a * inner ℝ v b * inner ℝ w c * inner ℝ x d := by
  let sx : ℝ := ∑ l, x l * d l
  let sw : ℝ := ∑ k, w k * c k
  let sv : ℝ := ∑ j, v j * b j
  -- Expand the contraction and rewrite the rank-one tensor into coordinate products.
  rw [apply_eq]
  simp_rw [rankOne_apply]
  -- Separate the four finite sums one index at a time until only Euclidean inner products remain.
  calc
    ∑ i, ∑ j, ∑ k, ∑ l, u i * v j * w k * x l * a i * b j * c k * d l
        = ∑ i, ∑ j, ∑ k, ((u i * a i) * (v j * b j) * (w k * c k)) * sx := by
            subst sx
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro j _
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro l _
            ring
    _ = ∑ i, ∑ j, (((u i * a i) * (v j * b j)) * sw) * sx := by
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro j _
            subst sw
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = ∑ i, ((u i * a i) * sv) * (sw * sx) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            calc
              ∑ j, (((u i * a i) * (v j * b j)) * sw) * sx
                  = ∑ j, ((u i * a i) * (v j * b j)) * (sw * sx) := by
                      refine Finset.sum_congr rfl ?_
                      intro j _
                      ring
              _ = ((u i * a i) * sv) * (sw * sx) := by
                      subst sv
                      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = (∑ i, u i * a i) * (sv * (sw * sx)) := by
            calc
              ∑ i, ((u i * a i) * sv) * (sw * sx)
                  = ∑ i, (u i * a i) * (sv * (sw * sx)) := by
                      refine Finset.sum_congr rfl ?_
                      intro i _
                      ring
              _ = (∑ i, u i * a i) * (sv * (sw * sx)) := by
                      rw [← Finset.sum_mul]
  -- Each factor is exactly the Euclidean inner product written in coordinates.
  subst sv sw sx
  simp [PiLp.inner_apply, mul_assoc, mul_comm]

/-- View a fourth-order tensor in the nested `PiLp 2` Hilbert space, preserving all four
coordinate indices. -/
@[expose] def flatten (V : _root_.Tensor4 n) : Flattened n :=
  WithLp.toLp 2 fun i : Fin n ↦
    WithLp.toLp 2 fun j : Fin n ↦
      WithLp.toLp 2 fun k : Fin n ↦
        WithLp.toLp 2 fun l : Fin n ↦ V i j k l

/-- Unfolding the canonical flattening recovers the original tensor coordinate. -/
@[simp] theorem flatten_apply
    (V : _root_.Tensor4 n) (i j k l : Fin n) :
    ((((flatten V).ofLp i).ofLp j).ofLp k).ofLp l = V i j k l := rfl

/-- The Frobenius norm of a fourth-order tensor is the `ℓ²` norm of its coordinate array. -/
@[expose] def frobeniusNorm (V : _root_.Tensor4 n) : ℝ :=
  ‖flatten V‖

/-- Unfolding `V.frobeniusNorm` through the canonical flattening gives the ambient `ℓ²` norm on
the fully flattened tensor coordinates. -/
theorem frobeniusNorm_eq_flatten_norm (V : _root_.Tensor4 n) :
    V.frobeniusNorm = ‖flatten V‖ := rfl

/-- Flattening preserves subtraction of fourth-order tensors coordinatewise. -/
lemma flatten_sub (V W : _root_.Tensor4 n) :
    flatten (V - W) = flatten V - flatten W := by
  ext i j k l
  change ((((flatten (V - W)).ofLp i).ofLp j).ofLp k).ofLp l =
    ((((flatten V - flatten W).ofLp i).ofLp j).ofLp k).ofLp l
  simp only [flatten_apply, WithLp.ofLp_sub, Pi.sub_apply]

/-- The Hilbert inner product of a flattened rank-one tensor with a flattened tensor equals
contraction of the latter tensor against the four rank-one factors. -/
lemma inner_flatten_rankOne
    (u v w x : EuclideanSpace ℝ (Fin n)) (V : _root_.Tensor4 n) :
    inner ℝ (flatten ⟪u, v, w, x⟫₄) (flatten V) = V.apply u v w x := by
  simp only [apply_eq, PiLp.inner_apply]
  change (∑ i, ∑ j, ∑ k, ∑ l, inner ℝ (⟪u, v, w, x⟫₄ i j k l) (V i j k l)) = _
  simp only [Real.inner_apply, rankOne_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- The flattened fourth tensor powers of a linearly independent family of Euclidean vectors
are linearly independent. -/
lemma linearIndependent_flatten_rankOne_diag {p : ℕ}
    (s : Fin p → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ s) :
    LinearIndependent ℝ (fun k : Fin p ↦ flatten ⟪s k, s k, s k, s k⟫₄) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro x hx j
  -- Fix three coordinates to reduce to a linear combination of the original vectors.
  have hcomb (a b c : Fin n) : ∑ i, (x i * s i a * s i b * s i c) • s i = 0 := by
    apply PiLp.ext
    intro d
    have h := congrArg
      (fun T : Flattened n ↦ (((T.ofLp a).ofLp b).ofLp c).ofLp d) hx
    change ((∑ i, (x i * s i a * s i b * s i c) • s i).ofLp d) =
      (0 : EuclideanSpace ℝ (Fin n)).ofLp d
    simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul, flatten_apply, rankOne_apply, mul_assoc] using h
  have hs_nonzero : ∃ a, s j a ≠ 0 := by
    by_contra hs
    apply hlin.ne_zero j
    apply PiLp.ext
    intro a
    by_contra hza
    exact hs ⟨a, hza⟩
  obtain ⟨a, ha⟩ := hs_nonzero
  have hcoeff := (Fintype.linearIndependent_iff.mp hlin) _ (hcomb a a a) j
  have hxmul : x j * (s j a) ^ 3 = 0 := by
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using hcoeff
  exact (mul_eq_zero.mp hxmul).resolve_right (pow_ne_zero 3 ha)

/-- A symmetric fourth-order tensor is invariant under permuting its four coordinate indices. -/
@[expose] def IsSymmetric (V : _root_.Tensor4 n) : Prop :=
  ∀ σ : Equiv.Perm (Fin 4), ∀ i : Fin 4 → Fin n,
    V (i (σ 0)) (i (σ 1)) (i (σ 2)) (i (σ 3)) = V (i 0) (i 1) (i 2) (i 3)

/-- The three adjacent coordinate symmetries imply invariance under each generator
`Equiv.swap t.castSucc t.succ` of `Perm (Fin 4)`. -/
private lemma adjacentSwapInvariant
    (V : _root_.Tensor4 n)
    (h01 : ∀ i j k l, V i j k l = V j i k l)
    (h12 : ∀ i j k l, V i j k l = V i k j l)
    (h23 : ∀ i j k l, V i j k l = V i j l k)
    (t : Fin 3) (idx : Fin 4 → Fin n) :
    V (idx ((Equiv.swap t.castSucc t.succ) 0))
      (idx ((Equiv.swap t.castSucc t.succ) 1))
      (idx ((Equiv.swap t.castSucc t.succ) 2))
      (idx ((Equiv.swap t.castSucc t.succ) 3)) =
      V (idx 0) (idx 1) (idx 2) (idx 3) := by
  -- Each generator is one of the three adjacent swaps from the statement, so `fin_cases`
  -- reduces directly to the corresponding hypothesis.
  fin_cases t
  · simpa [Equiv.swap_apply_def] using (h01 (idx 0) (idx 1) (idx 2) (idx 3)).symm
  · simpa [Equiv.swap_apply_def] using (h12 (idx 0) (idx 1) (idx 2) (idx 3)).symm
  · simpa [Equiv.swap_apply_def] using (h23 (idx 0) (idx 1) (idx 2) (idx 3)).symm

/-- A fourth-order tensor invariant under two permutations is invariant under their product. -/
private lemma permInvariantMul
    (V : _root_.Tensor4 n)
    {σ τ : Equiv.Perm (Fin 4)}
    (hσ : ∀ idx : Fin 4 → Fin n,
      V (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) (idx (σ 3)) =
        V (idx 0) (idx 1) (idx 2) (idx 3))
    (hτ : ∀ idx : Fin 4 → Fin n,
      V (idx (τ 0)) (idx (τ 1)) (idx (τ 2)) (idx (τ 3)) =
        V (idx 0) (idx 1) (idx 2) (idx 3)) :
    ∀ idx : Fin 4 → Fin n,
      V (idx ((σ * τ) 0)) (idx ((σ * τ) 1)) (idx ((σ * τ) 2)) (idx ((σ * τ) 3)) =
        V (idx 0) (idx 1) (idx 2) (idx 3) := by
  intro idx
  -- Apply invariance under the right factor to the reindexed coordinates, then under the left.
  calc
    V (idx ((σ * τ) 0)) (idx ((σ * τ) 1)) (idx ((σ * τ) 2)) (idx ((σ * τ) 3))
        = V ((idx ∘ σ) (τ 0)) ((idx ∘ σ) (τ 1)) ((idx ∘ σ) (τ 2)) ((idx ∘ σ) (τ 3)) := by
            simp [Equiv.Perm.mul_apply, Function.comp_apply]
    _ = V ((idx ∘ σ) 0) ((idx ∘ σ) 1) ((idx ∘ σ) 2) ((idx ∘ σ) 3) :=
          hτ (idx ∘ σ)
    _ = V (idx (σ 0)) (idx (σ 1)) (idx (σ 2)) (idx (σ 3)) := rfl
    _ = V (idx 0) (idx 1) (idx 2) (idx 3) := hσ idx

/-- Invariance under the three adjacent transpositions implies invariance under every
permutation of the four slots. -/
private lemma isSymmetricOfAdjacentTranspositions
    (V : _root_.Tensor4 n)
    (h01 : ∀ i j k l, V i j k l = V j i k l)
    (h12 : ∀ i j k l, V i j k l = V i k j l)
    (h23 : ∀ i j k l, V i j k l = V i j l k) :
    IsSymmetric V := by
  intro σ idx
  have hgen :
      σ ∈ Submonoid.closure (Set.range fun t : Fin 3 ↦ Equiv.swap t.castSucc t.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ 3]
    simp
  -- The adjacent swaps generate the whole permutation group, and the invariance predicate is
  -- closed under those generators, the identity, and multiplication.
  exact Submonoid.closure_induction
    (s := Set.range fun t : Fin 3 ↦ Equiv.swap t.castSucc t.succ)
    (motive := fun τ _ ↦ ∀ idx : Fin 4 → Fin n,
      V (idx (τ 0)) (idx (τ 1)) (idx (τ 2)) (idx (τ 3)) =
        V (idx 0) (idx 1) (idx 2) (idx 3))
    (fun τ hτ idx => by
      rcases hτ with ⟨t, rfl⟩
      exact adjacentSwapInvariant V h01 h12 h23 t idx)
    (by
      intro idx
      rfl)
    (fun τ υ hτ hυ hτinv hυinv idx => permInvariantMul V hτinv hυinv idx)
    hgen idx

/-- A fourth-order tensor is symmetric exactly when it is invariant under each of the three
adjacent transpositions generating `Perm (Fin 4)`. -/
theorem isSymmetric_iff_adjacent_transpositions
    (V : _root_.Tensor4 n) :
    IsSymmetric V ↔
      (∀ i j k l, V i j k l = V j i k l) ∧
        (∀ i j k l, V i j k l = V i k j l) ∧
          ∀ i j k l, V i j k l = V i j l k := by
  constructor
  · intro hsymm
    -- Read off the three adjacent swaps directly from the full permutation-invariance axiom.
    refine ⟨?_, ?_, ?_⟩
    · intro i j k l
      simpa [Equiv.swap_apply_def] using (hsymm (Equiv.swap 0 1) ![i, j, k, l]).symm
    · intro i j k l
      simpa [Equiv.swap_apply_def] using (hsymm (Equiv.swap 1 2) ![i, j, k, l]).symm
    · intro i j k l
      simpa [Equiv.swap_apply_def] using (hsymm (Equiv.swap 2 3) ![i, j, k, l]).symm
  · intro h
    -- The three adjacent swaps generate `Perm (Fin 4)`, so the helper closure argument applies.
    rcases h with ⟨h01, h12, h23⟩
    exact isSymmetricOfAdjacentTranspositions V h01 h12 h23

end Tensor4

end
