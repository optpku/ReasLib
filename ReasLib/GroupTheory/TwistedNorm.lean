/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.List.Range

/-! # Twisted products of iterated endomorphisms -/

@[expose] public noncomputable section

variable {M G : Type*} [Monoid M] [Group G] {K : Subgroup G}

/-- The twisted norm δ · τ(δ) ⋯ τ^{p−1}(δ) of δ in the monoid M, for a map τ : M → M. -/
@[local simp] def twistedNorm (τ : M → M) p δ := ((List.range p).map (τ^[·] δ)).prod

/-- Split off the initial factor, without a multiplicativity hypothesis on the twist. -/
lemma twistedNorm_succ_apply (τ : M → M) p δ :
    twistedNorm τ (p + 1) δ = δ * twistedNorm τ p (τ δ) := by
  simp [List.range_succ_eq_map, Function.iterate_succ_apply, Function.comp_def]

lemma twistedNorm_mem τ p (h : ∀ k ∈ K, τ k ∈ K) {δ} (hδ : δ ∈ K) :
    twistedNorm τ p δ ∈ K := by
  induction p generalizing δ with
  | zero => simp
  | succ p ih => rw [twistedNorm_succ_apply]; exact K.mul_mem hδ (ih (h δ hδ))

lemma map_twistedNorm {Γ : Type*} [Monoid Γ] {σ τ} (e : Γ →* M)
    (h : ∀ δ, e (τ δ) = σ (e δ)) p (δ) :
    e (twistedNorm τ p δ) = twistedNorm σ p (e δ) := by
  induction p generalizing δ with
  | zero => simp
  | succ p ih => rw [twistedNorm_succ_apply, map_mul, ih, h, twistedNorm_succ_apply]

lemma twistedNorm_succ' (τ : M →* M) p δ : twistedNorm τ (p + 1) δ =
    δ * τ (twistedNorm τ p δ) := by
  rw [map_twistedNorm τ (σ := τ) (fun _ => rfl), twistedNorm_succ_apply]

/-- A telescoping product for a twisted conjugate along a finite orbit. -/
lemma twistedNorm_conj_apply (τ : G →* G) (p : ℕ) (y δ : G) :
    twistedNorm τ p (y⁻¹ * δ * τ y) = y⁻¹ * twistedNorm τ p δ * τ^[p] y := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [twistedNorm_succ', ih, twistedNorm_succ' τ p δ, Function.iterate_succ_apply']
    simp [mul_assoc]

lemma twistedNorm_conj (τ : G →* G) p {y} (h : τ^[p] y = y) δ :
    twistedNorm τ p (y⁻¹ * δ * τ y) = y⁻¹ * twistedNorm τ p δ * y := by
  rw [twistedNorm_conj_apply, h]

end
