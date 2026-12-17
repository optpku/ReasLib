/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Ordered eigenvalues of a finite Hermitian matrix

For a matrix on `Fin n`, transport the sorted spectrum along the order-preserving
cast of indices. The arbitrary equivalence used to index the eigenvector basis
is only used to identify the range of the spectrum.
-/

public section

noncomputable section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜}

/-- Eigenvalues in nonincreasing order, indexed directly by `Fin n`. -/
abbrev IsHermitian.orderedEigenvalue (h : A.IsHermitian) (i : Fin n) : ℝ :=
  h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

lemma IsHermitian.orderedEigenvalue_antitone (h : A.IsHermitian) :
    Antitone h.orderedEigenvalue := fun _ _ hij => h.eigenvalues₀_antitone hij

lemma IsHermitian.orderedEigenvalue_eq_eigenvalues (h : A.IsHermitian) (i : Fin n) :
    h.orderedEigenvalue i =
      h.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _))
        (Fin.cast (Fintype.card_fin n).symm i)) := by
  simp only [orderedEigenvalue, eigenvalues, Equiv.symm_apply_apply]

lemma PosDef.orderedEigenvalue_pos (h : A.PosDef) (i : Fin n) :
    0 < h.isHermitian.orderedEigenvalue i := by
  rw [h.isHermitian.orderedEigenvalue_eq_eigenvalues]
  exact h.eigenvalues_pos _

lemma IsHermitian.orderedEigenvalue_mem_Icc (h : A.IsHermitian) (i : Fin n) :
    h.orderedEigenvalue i ∈ Set.Icc
      (h.orderedEigenvalue ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) (Nat.succ_pos 0)⟩)
      (h.orderedEigenvalue ⟨0, (Nat.zero_lt_of_lt i.isLt)⟩) :=
  ⟨h.orderedEigenvalue_antitone (show i.val ≤ n - 1 by omega),
    h.orderedEigenvalue_antitone (show 0 ≤ i.val from Nat.zero_le _)⟩

end Matrix
