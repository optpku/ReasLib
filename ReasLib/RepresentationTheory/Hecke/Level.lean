/-
Integration reference: https://github.com/lsernau/grh-lean
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Group

/-! # Level spaces, abstract Hecke operators and weighted class sums -/

@[expose] public noncomputable section

open DoubleCoset Function

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

attribute [simp↓ low] finsum_eq_sum_of_fintype

/-- A representation is applied to a group element. -/
instance : CoeFun (Rep A G) (G → Module.End A ·) := ⟨(·.ρ)⟩

/-- The right regular representation of G on functions G → W: (g·F)(x) = F(xg). -/
@[simps! apply_apply] def rightRegular : Representation A G (G → W) := by
  use! fun g ↦ .funLeft A W (· * g) <;> aesop (add simp mul_assoc)

variable {A G W} (π : Representation A G W) (K Γ K' : Subgroup G)

/-- For a representation π of G, a subgroup K and a character χ of K, the submodule of vectors v
with π(k)v = χ(k)v for all k in K. -/
def levelSpace (χ : K →* A := 1) : Submodule A W := by
  use! {v | ∀ k, π k.1 v = χ k • v} <;> simp_all [smul_comm (χ _)]

/-- For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives g of G/K
(zero if infinitely many terms are nonzero): the action of f for vol K = 1. -/
noncomputable def heckeFun (f : G → A) : Module.End A W := ∑ᶠ q : G ⧸ K, f q.out • π q.out

/-- The Hecke operator of the double coset KgK: the sum of π(h) over chosen representatives h of
the cosets hK in KgK. -/
noncomputable def heckeCoset g := heckeFun π K ((doubleCoset g K K).indicator 1)

/-- The subgroup Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK. -/
def classAut g := Γ ⊓ K'.comap (MulAut.conj g⁻¹).toMonoidHom

/-- The set Γ\G/K of double cosets of a group G with respect to subgroups Γ and K. -/
abbrev DoubleCosets := @Quotient G _ Γ K'

variable {K H : Subgroup G} {Δ} [Group Δ] {π : Representation A G W}

@[simp] lemma mem_levelSpace {χ v} : v ∈ levelSpace π K χ ↔ ∀ k, π k.1 v = χ k • v := .rfl

lemma map_mem_levelSpace_of_commute {χ v a} : v ∈ levelSpace π K χ → (∀ k : K, Commute (π k) a) →
  a v ∈ levelSpace π K χ := by simp_all [commute_iff_eq, DFunLike.ext_iff]

@[simp] lemma mem_classAut {g γ} : γ ∈ classAut H K g ↔ γ ∈ H ∧
  g⁻¹ * γ * g ∈ K := by simp [classAut]

/-- Let e : Δ → G be a homomorphism and r a system of representatives of e(Δ)\G/K. Then every g
in G is e(γ) r(c) k for some class c, γ ∈ Δ, k ∈ K. -/
lemma exists_eq_map_mul_rep_mul (e : Δ →* G) K {r : _ → G} (hr : ∀ c, DoubleCoset.mk e.range K
  (r c) = c) g : ∃ c γ, ∃ k : K, g = e γ * r c * k := ⟨_, by simpa using (eq ..).1 (hr _)⟩

/-- Let e : Δ → G be a homomorphism and r a system of representatives of e(Δ)\G/K, and let Δ act
freely at the point r(d)K of G/K. Then e(γ) r(d)K = r(c)K only for c = d and γ = 1. -/
lemma eq_and_eq_one_of_doubleCoset_rep {e : Δ →* G} {r : _ → G} (hr : ∀ c, DoubleCoset.mk e.range K
  (r c) = c) {c d} (h : ∀ γ, (r d)⁻¹ * e γ * r d ∈ K → γ = 1) γ (H : (r c)⁻¹ * e γ * r d ∈ K) : c =
  d ∧ γ = 1 := by grind [
    (@DoubleCoset.eq _ _ e.range K (r d) (r c)).2 ⟨_, ⟨γ, rfl⟩, _, inv_mem H, by group⟩]

/-- The class sum of f: the sum over the double cosets c in Γ\G/K of f(g_c)/#(Γ ∩ g_c K g_c⁻¹),
g_c a chosen representative. -/
noncomputable def classSum [Module ℚ W] Γ K (f : G → W) := ∑ᶠ c,
    (Nat.card (classAut Γ K (c : Quotient Γ K).out) : ℚ)⁻¹ • f c.out

end
