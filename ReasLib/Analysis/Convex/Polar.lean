module

public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Basic

@[expose] public section

universe u

open scoped InnerProductSpace Pointwise

namespace Set

variable {𝓗 : Type u} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The one-sided polar of `C` consists of the vectors for which the extended-real supremum
of their inner products with points of `C` is at most one. -/
def innerPolar (C : Set 𝓗) : Set 𝓗 :=
  setOf fun u : 𝓗 ↦ sSup ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C) ≤ 1

/-- A vector belongs to the one-sided polar of `C` exactly when its inner product with
each point of `C` is at most one. -/
theorem mem_innerPolar_iff {C : Set 𝓗} {u : 𝓗} :
    u ∈ innerPolar C ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 1 := by
  change sSup ((fun x : 𝓗 ↦ (⟪x, u⟫_ℝ : EReal)) '' C) ≤ 1 ↔
    ∀ x ∈ C, ⟪x, u⟫_ℝ ≤ 1
  rw [sSup_le_iff]
  constructor
  · intro hu x hx
    have hxu : (⟪x, u⟫_ℝ : EReal) ≤ (1 : EReal) :=
      hu _ (Set.mem_image_of_mem _ hx)
    rwa [← EReal.coe_one, EReal.coe_le_coe_iff] at hxu
  · intro hu a ha
    rcases ha with ⟨x, hx, rfl⟩
    rw [← EReal.coe_one, EReal.coe_le_coe_iff]
    exact hu x hx

/-- A vector lies in the polar of `γ • C` exactly when its scalar multiple by `γ` lies
in the polar of `C`, since a real scalar can be transferred between the inner product slots. -/
private lemma mem_innerPolar_smul_iff (C : Set 𝓗) (γ : ℝ) {u : 𝓗} :
    u ∈ innerPolar (γ • C) ↔ γ • u ∈ innerPolar C := by
  rw [mem_innerPolar_iff, mem_innerPolar_iff]
  constructor
  · intro hu x hx
    have hsmul : γ • x ∈ γ • C := Set.smul_mem_smul_set hx
    simpa [real_inner_smul_left, real_inner_smul_right, mul_comm] using hu (γ • x) hsmul
  · intro hu y hy
    rcases Set.mem_smul_set.mp hy with ⟨x, hx, rfl⟩
    simpa [real_inner_smul_left, real_inner_smul_right, mul_comm] using hu x hx

/-- For a positive real scalar `γ`, the one-sided polar of `γ • C` is the dilation
of the polar of `C` by the reciprocal scalar `γ⁻¹`. -/
theorem innerPolar_smul_eq_inv_smul
    (C : Set 𝓗) {γ : ℝ} (hγ : 0 < γ) :
    innerPolar (γ • C) = γ⁻¹ • innerPolar C := by
  ext u
  rw [Set.mem_inv_smul_set_iff₀ (ne_of_gt hγ)]
  exact mem_innerPolar_smul_iff C γ

end Set
