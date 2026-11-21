module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import ReasLib.Algebra.Group.Action.Stabilizer

public section

universe u v

namespace Subgroup

variable {G : Type u} {Ω : Type v} [Group G] [PseudoMetricSpace Ω] [MulAction G Ω]

/-- If `X₀` generates the stabilizer of the basepoint `o`, each `k`-short orbit step
out of `o` has a representative in `X₁` with the same image of `o`, and every point
in the orbit of `o` is reached by a finite list product of such steps, then
`X₀ ∪ X₁` generates the group. -/
theorem closure_union_eq_top_of_short_orbit_steps (o : Ω) (X₀ X₁ : Set G) (k : ℝ)
    (hX₀ : Subgroup.closure X₀ = MulAction.stabilizer G o)
    (hX₁ : ∀ g : G, dist o (g • o) ≤ k → ∃ x ∈ X₁, x • o = g • o)
    (hsteps : ∀ g : G, ∃ l : List G, (∀ a ∈ l, dist o (a • o) ≤ k) ∧ l.prod • o = g • o) :
    Subgroup.closure (X₀ ∪ X₁) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 ?_
  intro g
  let H : Subgroup G := Subgroup.closure (X₀ ∪ X₁)
  have hX₀H : Subgroup.closure X₀ ≤ H :=
    Subgroup.closure_mono fun _ hx ↦ Or.inl hx
  have hstabH : MulAction.stabilizer G o ≤ H := hX₀ ▸ hX₀H
  have hshortH : ∀ a : G, dist o (a • o) ≤ k → a ∈ H := by
    intro a ha
    obtain ⟨x, hxX₁, hxo⟩ := hX₁ a ha
    have hx : x ∈ H := Subgroup.subset_closure (Or.inr hxX₁)
    exact mem_of_stabilizer_le_of_smul_eq hstabH hx hxo
  change g ∈ H
  obtain ⟨l, hlshort, hlg⟩ := hsteps g
  have hl : l.prod ∈ H :=
    Subgroup.list_prod_mem H fun a ha ↦ hshortH a (hlshort a ha)
  exact mem_of_stabilizer_le_of_smul_eq hstabH hl hlg

end Subgroup
