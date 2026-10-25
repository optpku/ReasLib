module

public import ReasLib.InformationTheory.Sparsity

@[expose] public section

variable {ι : Type*}
variable {α : Type*} [Zero α]

notation "C_[" s "]" => sSparseVectors s

#check (sSparseVectors : ℕ → Set (ι → α))

/- Definition 6.12: a vector belongs to `C_s` exactly when it has at most `s` nonzero
coordinates. -/
#check (mem_sSparseVectors_iff :
  ∀ (s : ℕ) (x : ι → α), x ∈ C_[s] ↔ (Function.support x).encard ≤ s)

section Finite

variable [Fintype ι] [DecidableEq α]

#check (support_encard_eq_hammingNorm :
  ∀ (x : ι → α), (Function.support x).encard = hammingNorm x)

#check (mem_sSparseVectors_iff_hammingNorm_le :
  ∀ (s : ℕ) (x : ι → α), x ∈ C_[s] ↔ hammingNorm x ≤ s)

end Finite

end
