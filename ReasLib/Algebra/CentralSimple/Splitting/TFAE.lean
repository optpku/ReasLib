/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Split/CentralSimple.lean
-/

module

public import ReasLib.Algebra.CentralSimple.Splitting.Separable
import ReasLib.Tactic.EgaSgaAttribute
import ReasLib.Tactic.StacksAttribute

/-! # Characterizations of finite central simple algebras -/

@[expose] public section

universe u v w

variable {k : Type u} {A : Type v} [Field k] [Ring A] [Algebra k A]

variable (k A)

/-- **Stacks 0753**: for a `k`-algebra `A` the following are equivalent.

1. `A` is a finite central simple `k`-algebra.
2. `A` is a finite-dimensional `k`-vector space, `k` is the centre of `A`, and `A` has no
   nontrivial two-sided ideal.
3. `A ⊗ k̄` is a matrix algebra over `k̄`.
4. `A ⊗ kˢᵉᵖ` is a matrix algebra over `kˢᵉᵖ`.
5. `A ⊗ k'` is a matrix algebra over `k'` for some finite Galois `k'/k`.
6. `A ≅ Mat(n, K)` for some `n ≥ 1` and some finite central division algebra `K` over `k`.

Each of (2)–(6) is proved equivalent to (1) directly. Descent in (3)–(5) uses
`Algebra.IsSplit.finite_central_simple`. -/
@[stacks 0753, sga "4½ Arcata 3.1.1"]
theorem Algebra.isCentralSimple_tfae (k_bar : Type w) [Field k_bar] [Algebra k k_bar]
    [IsAlgClosed k_bar] [Algebra.IsAlgebraic k k_bar] :
    [ Module.Finite k A ∧ Algebra.IsCentral k A ∧ IsSimpleRing A,
      Module.Finite k A ∧ Subalgebra.center k A = ⊥ ∧ IsSimpleOrder (TwoSidedIdeal A),
      Algebra.IsSplit k A k_bar,
      Algebra.IsSplit k A (separableClosure k k_bar),
      ∃ K : IntermediateField k k_bar, Module.Finite k K ∧ IsGalois k K ∧ Algebra.IsSplit k A K,
      ∃ (n : ℕ) (_ : NeZero n) (D : Type v) (_ : DivisionRing D) (_ : Algebra k D)
        (_ : Module.Finite k D) (_ : Algebra.IsCentral k D),
        Nonempty (A ≃ₐ[k] Matrix (Fin n) (Fin n) D) ].TFAE := by
  tfae_have 1 → 2 := fun ⟨h1, h2, h3⟩ => ⟨h1, h2.center_eq_bot, h3.simple⟩
  tfae_have 2 → 1 := fun ⟨h1, h2, h3⟩ => ⟨h1, ⟨h2.le⟩, ⟨h3⟩⟩
  tfae_have 1 → 3 := fun ⟨_, _, _⟩ => Algebra.IsSplit.of_isAlgClosed
  tfae_have 1 → 4 := fun ⟨_, _, _⟩ => by
    obtain ⟨K, _, _, hK⟩ := Algebra.IsCentralSimple.exists_finite_sep_split
      (k := k) (A := A) (k_bar := k_bar)
    let : Algebra K (separableClosure k k_bar) :=
      (IntermediateField.inclusion (le_separableClosure k k_bar K)).toRingHom.toAlgebra
    have : IsScalarTower k K (separableClosure k k_bar) := .of_algebraMap_eq fun _ => rfl
    exact hK.of_isScalarTower _
  tfae_have 1 → 5 := fun ⟨_, _, _⟩ =>
    Algebra.IsCentralSimple.exists_finite_galois_split
  tfae_have 1 → 6 := fun ⟨_, _, _⟩ => by
    have : IsArtinianRing A := IsArtinianRing.of_finite k A
    obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite k A
    have : Algebra.IsCentral k D := .of_matrix (Fin n) (h := .of_algEquiv k _ _ e)
    exact ⟨n, hn, D, ‹_›, ‹_›, ‹_›, ‹_›, ⟨e⟩⟩
  tfae_have 3 → 1 := fun h => h.finite_central_simple _
  tfae_have 4 → 1 := fun h => h.finite_central_simple _
  tfae_have 5 → 1 := fun ⟨K, _, _, hK⟩ => hK.finite_central_simple _
  tfae_have 6 → 1 := fun ⟨n, _, D, _, _, _, _, ⟨e⟩⟩ => by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 (NeZero.pos n)
    exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, .of_algEquiv k _ _ e.symm,
      .of_ringEquiv e.symm.toRingEquiv (IsSimpleRing.matrix (Fin n) D)⟩
  tfae_finish
