module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Convex sets in real vector spaces

Characterizations of convexity for subsets of real vector spaces.
-/

universe u v

/-- If a product of sets is convex and the right factor contains a point, then the
left factor is convex by projecting convex combinations from a slice at that point. -/
public theorem convex_of_prod_right_nonempty {𝕜 E F : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [AddCommMonoid F] [SMul 𝕜 E] [SMul 𝕜 F]
    {t : Set F} (ht : t.Nonempty) (s : Set E) :
    Convex 𝕜 (s ×ˢ t) → Convex 𝕜 s := by
  obtain ⟨z, hz⟩ := ht
  intro hprod
  refine convex_iff_add_mem.2 ?_
  intro x hx y hy a b ha hb hab
  have hxz : (x, z) ∈ s ×ˢ t := ⟨hx, hz⟩
  have hyz : (y, z) ∈ s ×ˢ t := ⟨hy, hz⟩
  exact (Set.mem_prod.mp ((convex_iff_add_mem.1 hprod) hxz hyz ha hb hab)).1

/-- A subset of a real vector space is convex exactly when it contains every combination
`t • x + (1 - t) • y` of its points with `t ∈ [0, 1]`. -/
public theorem convex_iff_smul_add_sub_mem {E : Type u} [AddCommGroup E] [Module ℝ E] (C : Set E) :
    Convex ℝ C ↔
      ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        t • x + (1 - t) • y ∈ C := by
  constructor
  · intro h
    exact fun {x} {y} hx hy {t} ht ↦
      (convex_iff_add_mem.1 h) hx hy ht.1 (sub_nonneg.2 ht.2) (by ring)
  · intro h
    refine convex_iff_add_mem.2 ?_
    intro x hx y hy a b ha hb hab
    have ha1 : a ≤ (1 : ℝ) := by linarith
    have hb' : b = 1 - a := by linarith
    simpa [hb'] using h hx hy ⟨ha, ha1⟩

/-- A point of a convex subset of `ℝ` outside its interior is a lower or upper order
endpoint of the set. -/
public theorem endpointOrder_of_mem_convex_not_mem_interior
    {s : Set ℝ} (hs : Convex ℝ s) {x : ℝ} (_hx : x ∈ s) (hx_int : x ∉ interior s) :
    (∀ y ∈ s, x ≤ y) ∨ (∀ y ∈ s, y ≤ x) := by
  by_contra hendpoint
  have hy_exists : ∃ y ∈ s, y < x := by
    by_contra hy_exists
    apply hendpoint
    left
    intro y hy
    by_contra hxy
    exact hy_exists ⟨y, hy, lt_of_not_ge hxy⟩
  have hz_exists : ∃ z ∈ s, x < z := by
    by_contra hz_exists
    apply hendpoint
    right
    intro z hz
    by_contra hxz
    exact hz_exists ⟨z, hz, lt_of_not_ge hxz⟩
  rcases hy_exists with ⟨y, hy, hyx⟩
  rcases hz_exists with ⟨z, hz, hxz⟩
  have hs_ord : Set.OrdConnected s := hs.ordConnected
  have hIoo_subset : Set.Ioo y z ⊆ s := by
    intro w hw
    exact hs_ord.out hy hz ⟨hw.1.le, hw.2.le⟩
  have hxIoo : x ∈ Set.Ioo y z := ⟨hyx, hxz⟩
  -- A point with domain points strictly on both sides lies in an open interval contained in `s`.
  exact hx_int <| mem_interior_iff_mem_nhds.mpr <|
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxIoo) hIoo_subset

open scoped BigOperators Pointwise

/-- A subset `C` of a real module is convex exactly when it is closed under combinations
`a • x + (1 - a) • y` with `0 < a < 1`, expressed setwise as
`a • C + (1 - a) • C ⊆ C`. -/
public theorem convex_iff_smul_add_one_sub_smul_subset
    {E : Type u} [AddCommMonoid E] [Module ℝ E] (C : Set E) :
    Convex ℝ C ↔ ∀ a : ℝ, 0 < a → a < 1 → a • C + (1 - a) • C ⊆ C := by
  constructor
  · intro hC a ha hlt
    exact hC.set_combo_subset ha.le (sub_nonneg.mpr hlt.le) (by ring)
  · intro hC
    refine convex_iff_forall_pos.2 ?_
    intro x hx y hy a b ha hb hab
    have hsubset : a • C + (1 - a) • C ⊆ C := hC a ha (by linarith)
    have hmem : a • x + (1 - a) • y ∈ a • C + (1 - a) • C :=
      Set.add_mem_add ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have hb' : b = 1 - a := by linarith
    exact hsubset (by simpa [hb'] using hmem)

/-- A finite Minkowski sum of sets scaled by arbitrary real coefficients is convex
if each set indexed by the finset is convex. -/
public theorem convex_sum_smul {ι : Type u} {E : Type v} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (α : ι → ℝ) (C : ι → Set E) (hC : ∀ i ∈ s, Convex ℝ (C i)) :
    Convex ℝ (∑ i ∈ s, α i • C i) := by
  exact convex_sum (fun i ↦ α i • C i) fun i hi ↦ (hC i hi).smul (α i)

namespace Set

variable {E : Type u} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]

/-- A subset of a real module equipped with a topology is closed convex if it is
topologically closed and convex over `ℝ`. -/
@[expose] public def ClosedConvex (C : Set E) : Prop :=
  IsClosed C ∧ Convex ℝ C

/-- A set is closed convex exactly when it is closed and convex over `ℝ`. -/
public theorem closedConvex_iff {C : Set E} :
    ClosedConvex C ↔ IsClosed C ∧ Convex ℝ C :=
  Iff.rfl

namespace ClosedConvex

/-- A closed convex set is closed. -/
public theorem isClosed {C : Set E} (hC : ClosedConvex C) : IsClosed C :=
  hC.1

/-- A closed convex set is convex over `ℝ`. -/
public theorem convex {C : Set E} (hC : ClosedConvex C) : Convex ℝ C :=
  hC.2

end ClosedConvex

end Set
