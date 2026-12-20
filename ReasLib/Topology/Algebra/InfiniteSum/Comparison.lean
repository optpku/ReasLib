/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Field

/-! Compare nonnegative products in an ordered type such as `ℝ`, where
multiplication by an arbitrary element need not preserve the order. -/

public section

theorem HasProd.le_of_nonneg {ι α : Type*} [CommMonoidWithZero α] [Preorder α]
    [ZeroLEOneClass α] [PosMulMono α] [TopologicalSpace α]
    [OrderClosedTopology α] {L : SummationFilter ι} [L.NeBot]
    {f g : ι → α} {a b : α} (hf : HasProd f a L) (hg : HasProd g b L)
    (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : a ≤ b :=
  le_of_tendsto_of_tendsto' hf hg fun _ ↦
    Finset.prod_le_prod₀ (fun i _ ↦ h₀ i) (fun i _ ↦ h i)

variable {α R : Type*} [SeminormedCommRing R] [NormMulClass R] [NormOneClass R]
 {f : α → R} {x : R}

lemma HasProd.nnnorm (hfx : HasProd f x) : HasProd (‖f ·‖₊) ‖x‖₊ := by
  simp only [HasProd, ← nnnorm_prod, SummationFilter.unconditional_filter] at ⊢ hfx
  exact Filter.Tendsto.nnnorm hfx

theorem Multipliable.nnnorm (hf : Multipliable f) : Multipliable (‖f ·‖₊) :=
  let ⟨x, hx⟩ := hf; ⟨‖x‖₊, hx.nnnorm⟩

lemma Multipliable.nnnorm_tprod (hf : Multipliable f) : ‖∏' i, f i‖₊ = ∏' i, ‖f i‖₊ :=
  hf.hasProd.nnnorm.tprod_eq.symm
