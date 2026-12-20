/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Ultrafilter

/-! # Cyclic endomorphisms with a tame level and completeness for integral ideals -/

@[expose] public noncomputable section

variable {R : Type*} [CommRing R]

/-- σ^p = 1, p > 0, σ(m) = m, some e has ∑_{i<p} σ^i(e) ≡ 1 mod m, and for 0 < i < p every prime
ideal modulo which σ^i is the identity contains m. -/
def IsTameAtLevel (σ : R →+* R) p m := σ m = m ∧ (∃ e, m ∣ ∑ i ∈ .range p, (σ ^ i) e - 1)
    ∧ σ ^ p = 1 ∧ 0 < p ∧ ∀ i ∈ Set.Ioo 0 p, ∀ P [Ideal.IsPrime P], (∀ x, (σ ^ i) x - x ∈ P) → m ∈ P

/-- Every sequence in R has a unique limit along the hyperfilter on ℕ, for the topology given by
the ideals MR, M a nonzero natural number. -/
def IsProfiniteRing R [CommRing R] := ∀ x : ℕ → R, ∃! L, ∀ M ≠ 0, ∀ᶠ N in .hyperfilter ℕ,
  M.cast ∣ x N - L

end
