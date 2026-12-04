/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.FunctionSymmetry.PermutationSymmetry

/-!
# Spectral functions of real symmetric matrices

A symmetric spectral function factors through the eigenvalue vector by
a proper, permutation-symmetric extended-real profile. Permutation
symmetry makes the value independent of the ordering of the eigenvalues.
Realizing eigenvalue lists with diagonal matrices shows that a finite
value of the profile gives a finite value of the matrix function, so the
factorization preserves properness.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

open Matrix

noncomputable section

variable {n : ℕ}

/-- A proper permutation-symmetric eigenvalue factorization of `g` consists of an associated
 permutation-symmetric function on `ℝ^n` whose composition with
`symmetricEigenvalues_7_23` recovers `g`. -/
inductive HasPermutationSymmetricEigenvalueFactorization (g : symmetricMatrices n → EReal) : Prop
  | mk
      (associatedFunction : (Fin n → ℝ) → EReal)
      (associatedFunction_isProper : IsProperExtendedRealFunction associatedFunction)
      (associatedFunction_isPermutationSymmetric :
        IsPermutationSymmetricFunction associatedFunction)
      (comp_eq : g = associatedFunction ∘ symmetricEigenvalues_7_23) :
      HasPermutationSymmetricEigenvalueFactorization g

private theorem diagonal_mem_symmetricMatrices (x : Fin n → ℝ) :
    Matrix.diagonal (descendingRearrangement x) ∈ symmetricMatrices n := by
  -- Membership in the real symmetric matrix space means symmetry of the underlying matrix;
  -- diagonal matrices are symmetric.
  rw [mem_symmetricMatrices_iff]
  simp

private noncomputable def descendingDiagonalMatrix (x : Fin n → ℝ) : symmetricMatrices n :=
  ⟨Matrix.diagonal (descendingRearrangement x), diagonal_mem_symmetricMatrices x⟩

private theorem diagonal_eigenvalues_zero_indexed (x : Fin n → ℝ) :
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (descendingRearrangement x)
    let hA : A.IsHermitian := by
      simp [A]
    hA.eigenvalues₀ = fun j : Fin (Fintype.card (Fin n)) ↦ descendingRearrangement x (Fin.cast (by simp) j) := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (descendingRearrangement x)
  let hA : A.IsHermitian := by
    simp [A]
  have hcast_anti :
      Antitone (fun j : Fin (Fintype.card (Fin n)) ↦ descendingRearrangement x (Fin.cast (by simp) j)) := by
    -- Transport the antitonicity of `(descendingRearrangement x)` across the order-preserving `Fin.cast`.
    simpa using! (descendingRearrangement_antitone x).comp_monotone
      (show Monotone (fun j : Fin (Fintype.card (Fin n)) ↦ Fin.cast (by simp) j) by
        intro a b hab
        simpa using hab)
  have hroots :
      A.charpoly.roots =
        Multiset.map
          (RCLike.ofReal ∘ fun j : Fin (Fintype.card (Fin n)) ↦ descendingRearrangement x (Fin.cast (by simp) j))
          Finset.univ.val := by
    -- The characteristic polynomial of a diagonal matrix factors into linear terms, so its roots
    -- are precisely the diagonal entries counted with multiplicity.
    rw [show A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (descendingRearrangement x i)) by
      simpa [A] using Matrix.charpoly_diagonal (descendingRearrangement x)]
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort :
      (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (fun j : Fin (Fintype.card (Fin n)) ↦ descendingRearrangement x (Fin.cast (by simp) j)) := by
    -- Both sides are the decreasing sort of the same multiset of real roots.
    simp_rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, RCLike.ofReal_re, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hcast_anti.sortedGE_ofFn
  exact List.ofFn_inj.1 (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private theorem symmetricEigenvalues_descendingDiagonalMatrix_eq_comp_perm (x : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n),
      symmetricEigenvalues_7_23 (descendingDiagonalMatrix x) = descendingRearrangement x ∘ σ := by
  classical
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (descendingRearrangement x)
  let hA : A.IsHermitian := by
    simp [A]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (by simp)
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (by simp)
  let σ : Equiv.Perm (Fin n) := e.symm.trans c
  refine ⟨σ, ?_⟩
  ext i
  -- Route correction: `Matrix.IsHermitian.eigenvalues` on `Fin n` is only a reindex of the
  -- canonical sorted spectrum, so the diagonal realization is exact only up to permutation.
  rw [symmetricEigenvalues_7_23_apply]
  change hA.eigenvalues₀ (e.symm i) = descendingRearrangement x (σ i)
  rw [diagonal_eigenvalues_zero_indexed (n := n) x]
  simp [σ, c, e, finCongr_apply]

-- Proof sketch: unpack the factorization witness, transport the `ne_bot` and nonempty effective
-- domain fields for the associated function across the identity `g = associatedFunction ∘
-- symmetricEigenvalues`, and realize a permutation of the decreasing rearrangement of a vector
-- in the effective domain by an explicit diagonal symmetric matrix.
/-- A permutation-symmetric eigenvalue factorization forces the target function on real
symmetric matrices to be proper. -/
theorem HasPermutationSymmetricEigenvalueFactorization.isProper
    {g : symmetricMatrices n → EReal} (hg : HasPermutationSymmetricEigenvalueFactorization g) :
    IsProperExtendedRealFunction g := by
  rcases hg with ⟨f, hf_proper, hf_perm, hcomp⟩
  refine
    { ne_bot := ?_
      effective_domain_nonempty := ?_ }
  · intro X
    -- The factorization reduces `g X` to the proper associated function evaluated on eigenvalues.
    rw [hcomp]
    exact hf_proper.ne_bot (symmetricEigenvalues_7_23 X)
  · rcases hf_proper.effective_domain_nonempty with ⟨x, hxmem⟩
    have hx : f x < ⊤ := by
      simpa [mem_effective_domain] using hxmem
    have hx_desc : f x = f (descendingRearrangement x) :=
      ((isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement f).1 hf_perm).2 x
    refine ⟨descendingDiagonalMatrix x, ?_⟩
    -- Realize `descendingRearrangement x` by a diagonal symmetric matrix and then use
    -- permutation symmetry to remove the harmless reindexing of `symmetricEigenvalues`.
    rw [mem_effective_domain]
    rw [hcomp]
    simp only [Function.comp_apply]
    rcases symmetricEigenvalues_descendingDiagonalMatrix_eq_comp_perm (n := n) x with ⟨σ, hσ⟩
    rw [hσ]
    have hσ_desc :
        f (descendingRearrangement x ∘ σ) =
          f (descendingRearrangement (descendingRearrangement x ∘ σ)) :=
      ((isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement f).1 hf_perm).2
        ((descendingRearrangement x) ∘ σ)
    rw [hσ_desc, descendingRearrangement_comp_perm, descendingRearrangement_idempotent]
    simpa [hx_desc] using hx

/-- An extended-real-valued function on real symmetric matrices is symmetric spectral when it
factors through the Hermitian eigenvalue-coordinate map via a proper permutation-symmetric
function on `ℝ^n`. -/
class IsSymmetricSpectralFunction (g : symmetricMatrices n → EReal) : Prop where
  has_permutation_symmetric_eigenvalue_factorization :
    HasPermutationSymmetricEigenvalueFactorization g

/-- A function on real symmetric matrices is symmetric spectral exactly when it has a proper
permutation-symmetric eigenvalue factorization. -/
theorem isSymmetricSpectralFunction_iff (g : symmetricMatrices n → EReal) :
    IsSymmetricSpectralFunction g ↔ HasPermutationSymmetricEigenvalueFactorization g := by
  constructor
  · intro hg
    exact hg.has_permutation_symmetric_eigenvalue_factorization
  · intro hg
    exact ⟨hg⟩

/-- A symmetric spectral function on real symmetric matrices is proper because its defining
eigenvalue factorization uses a proper associated function on `ℝ^n`. -/
instance (g : symmetricMatrices n → EReal) [hg : IsSymmetricSpectralFunction g] :
    IsProperExtendedRealFunction g :=
  hg.has_permutation_symmetric_eigenvalue_factorization.isProper

-- Proof sketch: take the representing permutation-symmetric function on `ℝ^n` to be the constant
-- zero function; then `0 = 0 ∘ symmetricEigenvalues` and the helper instance supplies the source
-- properness and permutation symmetry.
/-- The constant zero extended-real-valued function on real symmetric matrices is symmetric
spectral. -/
instance : IsSymmetricSpectralFunction (fun _ : symmetricMatrices n ↦ (0 : EReal)) := by
  refine ⟨?_⟩
  let hperm : IsPermutationSymmetricFunction (fun _ : Fin n → ℝ ↦ (0 : EReal)) := inferInstance
  -- Use the constant zero profile on `ℝ^n`; its composition with `symmetricEigenvalues` is still
  -- the constant zero function on the real symmetric matrix space.
  refine
    HasPermutationSymmetricEigenvalueFactorization.mk
      (fun _ : Fin n → ℝ ↦ (0 : EReal))
      hperm.toIsProperExtendedRealFunction
      hperm
      ?_
  ext X
  simp

