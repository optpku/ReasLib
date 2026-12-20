/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Hull

import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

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

/-- If a convex set contains zero, a positive dilate is contained in every larger
dilate of the set. -/
public theorem Convex.smul_set_subset_smul_set_of_zero_mem
    {E : Type u} [AddCommGroup E] [Module ℝ E] {C : Set E} (hC_convex : Convex ℝ C)
    (h0C : (0 : E) ∈ C) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    a • C ⊆ b • C := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hratio_mem : (a / b) • y ∈ C := by
    -- Contract the point `y` toward the origin inside the convex set.
    have hratio : a / b ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg ha.le hb.le
      · exact (div_le_one hb).2 hab
    exact hC_convex.smul_mem_of_zero_mem h0C hy hratio
  refine ⟨(a / b) • y, hratio_mem, ?_⟩
  -- Expanding the larger-scale witness recovers the original point.
  change b • ((a / b) • y) = a • y
  rw [smul_smul, mul_div_cancel₀ a hb.ne']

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

/-- A set in a real module is convex exactly when it contains
`(1 - t) • x + t • y` for each pair of its points and every `0 < t < 1`. -/
public theorem convex_iff_sub_smul_add_smul_mem_of_pos {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (C : Set E) :
    Convex ℝ C ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • x + t • y ∈ C := by
  constructor
  · intro hC x hx y hy t ht0 ht1
    exact convex_iff_forall_pos.mp hC hx hy (sub_pos.mpr ht1) ht0 (sub_add_cancel 1 t)
  · intro hC
    refine convex_iff_forall_pos.mpr ?_
    intro x hx y hy a b ha hb hab
    have hb1 : b < 1 := by linarith
    have hcoeff : 1 - b = a := by linarith
    simpa only [hcoeff] using hC x hx y hy b hb hb1

section

open scoped Pointwise

variable {X : Type u} [AddCommGroup X] [Module ℝ X]

omit [Module ℝ X] in
/-- A set closed under pointwise addition contains the sum of any two of its points. -/
private lemma add_mem_of_add_subset {C : Set X} (hAdd : C + C ⊆ C) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    x + y ∈ C := by
  -- Turn the elementwise assumptions into membership in the pointwise sum `C + C`.
  exact hAdd (Set.add_mem_add hx hy)

omit [Module ℝ X] in
/-- A set containing zero and closed under pointwise addition contains every natural
multiple of each of its points. -/
private lemma nsmul_mem_of_zero_add_subset {C : Set X} (h0C : (0 : X) ∈ C) (hAdd : C + C ⊆ C)
    {x : X} (hx : x ∈ C) : ∀ n : ℕ, n • x ∈ C := by
  intro n
  induction n with
  | zero =>
      -- The zeroth multiple is `0`, which belongs to `C` by assumption.
      simpa using h0C
  | succ n ihn =>
      -- Pass from `n • x` to `(n + 1) • x` by one more application of additive closure.
      simpa [succ_nsmul] using add_mem_of_add_subset hAdd ihn hx

/-- A convex set containing zero and closed under pointwise addition contains every
nonnegative real scalar multiple of each of its points. -/
public theorem Convex.smul_mem_of_zero_mem_add_subset {C : Set X} (hC_convex : Convex ℝ C)
    (h0C : (0 : X) ∈ C) (hAdd : C + C ⊆ C) {x : X} (hx : x ∈ C) {a : ℝ} (ha : 0 ≤ a) :
    a • x ∈ C := by
  obtain ⟨n, hna⟩ := exists_nat_ge a
  have hNx_nat : ((n + 1 : ℕ) • x) ∈ C := by
    -- First build a large natural multiple of `x` that still stays in `C`.
    exact nsmul_mem_of_zero_add_subset h0C hAdd hx (n + 1)
  have hNx : ((((n + 1 : ℕ) : ℝ)) • x) ∈ C := by
    -- Rewrite that natural multiple as a real scalar multiple.
    rw [Nat.cast_smul_eq_nsmul ℝ (n + 1) x]
    exact hNx_nat
  have hfrac : a / (((n + 1 : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · -- The rescaling factor is nonnegative because both numerator and denominator are.
      exact div_nonneg ha (by positivity)
    · -- It is at most `1` because `n + 1` was chosen to dominate `a`.
      have hle : a ≤ (((n + 1 : ℕ) : ℝ)) := by
        exact le_trans hna (by exact_mod_cast Nat.le_succ n)
      exact div_le_one_of_le₀ hle (by positivity)
  have hmem : (a / (((n + 1 : ℕ) : ℝ))) • ((((n + 1 : ℕ) : ℝ)) • x) ∈ C := by
    -- Convexity from `0` now contracts the large multiple back down.
    exact hC_convex.smul_mem_of_zero_mem h0C hNx hfrac
  have hscale : (a / (((n + 1 : ℕ) : ℝ))) • ((((n + 1 : ℕ) : ℝ)) • x) = a • x := by
    -- The chosen contraction exactly recovers the target scalar multiple.
    rw [smul_smul]
    have h : (a / (((n + 1 : ℕ) : ℝ))) * (((n + 1 : ℕ) : ℝ)) = a := by
      field_simp
    rw [h]
  exact hscale ▸ hmem

end

public section

section
variable {E : Type*} [AddCommGroup E]
open scoped Pointwise

/-- Translation by adding on the right equals translation by adding on the left. -/
private lemma image_add_right_eq_image_add_left (C : Set E)
    (a : E) :
    Set.image (fun x => x + a) C = Set.image (fun x => a + x) C := by
  ext y
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
    simp [add_comm]

variable [Module ℝ E]

/-- A nonempty convex set symmetric about the origin contains zero. -/
theorem Convex.zero_mem_of_eq_neg {C : Set E} (hC_nonempty : C.Nonempty)
    (hC_convex : Convex ℝ C) (hC_symmetric : C = -C) : (0 : E) ∈ C := by
  obtain ⟨y, hy⟩ := hC_nonempty
  have hy_neg : -y ∈ C := by
    rw [hC_symmetric, Set.mem_neg, neg_neg]
    exact hy
  simpa only [midpoint_self_neg] using hC_convex.midpoint_mem hy hy_neg

/-- Translating a convex set on the right by a vector preserves convexity. -/
theorem Convex.translate_right {C : Set E} (hC : Convex ℝ C) (a : E) :
    Convex ℝ ((fun x => x + a) '' C) := by
  simpa [image_add_right_eq_image_add_left C a] using hC.translate a

/-- A convex set equals the sum of its dilates with coefficients `r` and `1 - r`
when `0 ≤ r ≤ 1`. -/
theorem Convex.self_eq_smul_add_one_sub_smul {C : Set E} (hC : Convex ℝ C)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : C = r • C + (1 - r) • C := by
  simpa using hC.add_smul hr0 (sub_nonneg.mpr hr1)

/-- The sum of a convex set with itself is its dilation by two. -/
theorem Convex.add_self_eq_two_smul {C : Set E} (hC : Convex ℝ C) :
    C + C = (2 : ℝ) • C := by
  simpa only [one_smul, one_add_one_eq_two] using (hC.add_smul (p := (1 : ℝ)) (q := 1) zero_le_one zero_le_one).symm

/-- The threefold Minkowski sum of a convex set is its dilation by three. -/
theorem Convex.add_self_add_self_eq_three_smul {C : Set E} (hC : Convex ℝ C) :
    C + C + C = (3 : ℝ) • C := by
  rw [hC.add_self_eq_two_smul]
  convert (hC.add_smul (p := (2 : ℝ)) (q := 1) (by norm_num) zero_le_one).symm using 1 <;> norm_num
end

section
variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
open scoped Pointwise

private lemma upper_set_subset_add_nonneg {C1 : Set E} :
    {x : E | ∃ x1 ∈ C1, x1 ≤ x} ⊆ C1 + Set.Ici (0 : E) := by
  rintro x ⟨x1, hx1, hxle⟩
  exact Set.mem_add.mpr ⟨x1, hx1, x - x1, sub_nonneg.mpr hxle, by simp⟩

private lemma add_nonneg_subset_upper_set {C1 : Set E} :
    C1 + Set.Ici (0 : E) ⊆ {x : E | ∃ x1 ∈ C1, x1 ≤ x} := by
  rintro x hx
  rcases Set.mem_add.mp hx with ⟨x1, hx1, x2, hx2, rfl⟩
  exact ⟨x1, hx1, le_add_of_nonneg_right hx2⟩

variable [Module ℝ E] [PosSMulMono ℝ E]

/-- The upward closure of a convex set in an ordered real module is convex. -/
theorem Convex.upper_set_of_le {C1 : Set E} (hC1 : Convex ℝ C1) :
    Convex ℝ {x : E | ∃ x1 ∈ C1, x1 ≤ x} := by
  have heq : {x : E | ∃ x1 ∈ C1, x1 ≤ x} = C1 + Set.Ici (0 : E) :=
    Set.Subset.antisymm
      (fun x hx => upper_set_subset_add_nonneg hx)
      (fun x hx => add_nonneg_subset_upper_set hx)
  rw [heq]
  exact hC1.add (convex_Ici 0)
end

/-- A real linear map sends the convex hull of an indexed union to the convex
hull of the union of the images. -/
theorem LinearMap.image_convexHull_iUnion {ι E F : Type*}
    [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    (f : E →ₗ[ℝ] F) (C : ι → Set E) :
    f '' (convexHull ℝ (⋃ i, C i)) = convexHull ℝ (⋃ i, f '' C i) := by
  rw [f.image_convexHull, Set.image_iUnion]
