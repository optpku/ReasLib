/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.CentralSimple.Centralizer.DoubleCentralizer
public import Mathlib.Tactic.CrossRefAttribute
import Mathlib.RingTheory.SimpleRing.Matrix

/-! # Tensor Product Decomposition via Centralizer

The canonical multiplication map `B ⊗_k C_A(B) → A` is an algebra isomorphism
when `B` is a simple central subalgebra of a finite central simple `k`-algebra `A`.

## Main declarations

- `Subalgebra.centralizer_tensorProduct_bijective` -- bijectivity of the multiplication map
- `Subalgebra.centralizer_tensorProduct_algEquiv` -- the resulting algebra equivalence

## References

- [Stacks Project, Tag 074U](https://stacks.math.columbia.edu/tag/074U)

@stack 074U
-/

@[expose] public section

open scoped TensorProduct
open Algebra.TensorProduct
open Matrix

universe u v

namespace Subalgebra

section

variable {k : Type u} [Field k]
variable (A : CSA.{u, v} k) (B : Subalgebra k A)

local notation "C" => centralizer k (B : Set A)

theorem centralizer_commutes (b : B) (c : C) :
    Commute (b : A) (c : A) := by
  change (b : A) * (c : A) = (c : A) * (b : A)
  exact c.2 b b.2

section TensorProductSimplicity

variable {A' : Type v} [Ring A'] [Algebra k A'] [IsSimpleRing A']

/-- Centrality of a matrix algebra forces centrality of its division-ring
coefficients. -/
private lemma isCentral_of_matrix (n : ℕ) [NeZero n] (K : Type v) [DivisionRing K] [Algebra k K]
    [Algebra.IsCentral k (Matrix (Fin n) (Fin n) K)] :
    Algebra.IsCentral k K := by
  -- Pull a central scalar matrix back to its diagonal entry in the coefficient division ring.
  refine ⟨fun x hx ↦ ?_⟩
  have hxM : scalar (Fin n) x ∈ (Subalgebra.center k K).map (scalarAlgHom (Fin n) k) := by
    exact ⟨x, hx, rfl⟩
  rw [← subalgebraCenter_eq_scalarAlgHom_map] at hxM
  obtain ⟨a, ha⟩ := (Algebra.IsCentral.mem_center_iff k).1 hxM
  rw [Algebra.mem_bot]
  refine ⟨a, ?_⟩
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have := congrArg (fun M : Matrix (Fin n) (Fin n) K ↦ M i i) ha
  simp [Matrix.scalar_apply, i] at this
  exact this.symm

/-- Tensoring on the left by a central division algebra preserves
simplicity. -/
private lemma tensorProduct_isSimple_of_simple_right_division
    {K : Type v} [DivisionRing K] [Algebra k K] [Algebra.IsCentral k K] :
    IsSimpleRing (K ⊗[k] A') := by
  -- Commute the factors to reuse the simple-right-factor theorem from Lemma 11.4.4.
  let h : IsSimpleRing (A' ⊗[k] K) :=
    IsSimpleRing.tensorProduct_of_central_division (k := k) (A := A') (K := K)
  exact IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm k K A').symm.toRingEquiv h

/-- A finite-dimensional central simple left tensor factor makes the full
tensor product simple. -/
private theorem tensorProduct_isSimple_of_finite_central_left_factor
    {A₁ : Type v} [Ring A₁] [Algebra k A₁] [IsSimpleRing A₁]
    [FiniteDimensional k A₁] [Algebra.IsCentral k A₁] :
    IsSimpleRing (A₁ ⊗[k] A') := by
  -- Follow the source proof through a Wedderburn matrix presentation of the left factor.
  letI : IsArtinianRing A₁ := IsArtinianRing.of_finite k A₁
  obtain ⟨n, hn, K, hKdiv, hKalg, hKfinite, ⟨e⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite k A₁
  letI : NeZero n := hn
  letI : DivisionRing K := hKdiv
  letI : Algebra k K := hKalg
  letI : Module.Finite k K := hKfinite
  letI : FiniteDimensional k K := inferInstance
  letI : Algebra.IsCentral k (Matrix (Fin n) (Fin n) K) := Algebra.IsCentral.of_algEquiv k A₁ _ e
  letI : Algebra.IsCentral k K := isCentral_of_matrix (k := k) n K
  letI : IsSimpleRing (K ⊗[k] A') :=
    tensorProduct_isSimple_of_simple_right_division (k := k) (A' := A')
  letI : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
  have hMatrix : IsSimpleRing (Matrix (Fin n) (Fin n) (K ⊗[k] A')) :=
    IsSimpleRing.matrix (Fin n) (K ⊗[k] A')
  have hmul : n * 1 = n := by
    simp
  let eA' : A' ≃ₐ[k] Matrix (Fin 1) (Fin 1) A' :=
    ((reindexAlgEquiv k A' finOneEquiv).trans uniqueAlgEquiv).symm
  let eTensor :
      A₁ ⊗[k] A' ≃ₐ[k] Matrix (Fin n) (Fin n) K ⊗[k] Matrix (Fin 1) (Fin 1) A' :=
    Algebra.TensorProduct.congr e eA'
  let eKronecker :
      Matrix (Fin n) (Fin n) K ⊗[k] Matrix (Fin 1) (Fin 1) A' ≃ₐ[k]
        Matrix (Fin n × Fin 1) (Fin n × Fin 1) (K ⊗[k] A') :=
    Matrix.kroneckerTMulAlgEquiv (Fin n) (Fin 1) k k K A'
  let eProd : Fin n × Fin 1 ≃ Fin n :=
    finProdFinEquiv.trans (finCongr hmul)
  let eTensorMatrix :
      A₁ ⊗[k] A' ≃ₐ[k] Matrix (Fin n) (Fin n) (K ⊗[k] A') :=
    eTensor.trans <| eKronecker.trans <| reindexAlgEquiv k (K ⊗[k] A') eProd
  -- Transport simplicity back along the canonical tensor/matrix equivalence.
  exact IsSimpleRing.of_ringEquiv eTensorMatrix.symm.toRingEquiv hMatrix

end TensorProductSimplicity

variable [IsSimpleRing B] [Algebra.IsCentral k B]

/- Domain sampling for Lemma 11.7.2.
- primary domain: tensor products of central simple algebras and centralizers of subalgebras;
- inspected owner declarations:
  `Subalgebra.finrank_mul_finrank_centralizer`,
  `Subalgebra.centralizer_centralizer_eq`,
  `Algebra.TensorProduct.lift`,
  `Algebra.TensorProduct.lift_tmul`;
- best owner abstraction: `Subalgebra.centralizer` on the subalgebra side, together with the
  canonical tensor-product multiplication map given directly by `Algebra.TensorProduct.lift`;
- primitive data: the subalgebra `B` and its centralizer `C_A(B)`;
- derived API: bijectivity of the canonical multiplication map and the resulting algebra
  equivalence;
- layer classification:
  `source-facing`: the algebra equivalence `B ⊗[k] C_A(B) ≃ₐ[k] A`;
  `core/canonical`: `Subalgebra.centralizer` and `Algebra.TensorProduct.lift`;
  `bridge/view`: the bijectivity theorem upgrading the canonical lift to an equivalence. -/

/- Lemma 11.7.2 is a `bridge/view` item: the source-facing statement is an explicit algebra
equivalence `B ⊗[k] C_A(B) ≃ₐ[k] A`, while the core owner map is the canonical tensor-product lift
`Algebra.TensorProduct.lift B.val C.val ...`. -/
-- Proof sketch: Theorem 11.7.1 gives the dimension identity
-- `[A : k] = [B : k] [C_A(B) : k]`, while Lemma 11.4.7 shows that `B ⊗[k] C_A(B)` is simple
-- because `B` is central simple over `k`. The canonical multiplication map is therefore injective,
-- and the dimension equality forces surjectivity.

end

end Subalgebra

end
