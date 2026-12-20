/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Group.Basic
public import ReasLib.Logic.Function.FixedPoints
public import ReasLib.Topology.EMetricSpace.Nonexpansive
import Mathlib.Tactic.Linarith

/-!
# Firm, strict, and quasi-nonexpansive maps

Firm nonexpansiveness bounds the squared change in a map and its residual by the
squared change in the input. Quasi-nonexpansiveness compares distances to fixed
points, with firm and strict variants. Common fixed-point sets of firmly
quasi-nonexpansive maps on the whole space are closed.

For two quasi-nonexpansive self-maps with a common fixed point, strict
quasi-nonexpansiveness of either factor identifies the fixed-point set of the
composition with the intersection. If both factors are strict, the composition
is strictly quasi-nonexpansive.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator
  Theory in Hilbert Spaces*, Chapters 4 and 5.
-/

@[expose] public section

universe u

open Set

section

variable {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β] {T : α → β}

/-- A map with Lipschitz constant one does not increase the norm of differences. -/
theorem LipschitzWith.norm_sub_le_of_one (h : LipschitzWith 1 T) (x y : α) :
    ‖T x - T y‖ ≤ ‖x - y‖ := by
  simpa only [dist_eq_norm] using h.dist_le_of_one x y

/-- A map with Lipschitz constant one on `D` does not increase the norm of differences
between points of `D`. -/
theorem LipschitzOnWith.norm_sub_le_of_one {D : Set α} (h : LipschitzOnWith 1 T D) (x y : α)
    (hx : x ∈ D) (hy : y ∈ D) : ‖T x - T y‖ ≤ ‖x - y‖ := by
  simpa only [dist_eq_norm] using h.dist_le_of_one x y hx hy

/-- Between normed additive commutative groups, strict nonexpansiveness is equivalent to
strict decrease of the norm of differences between distinct inputs. -/
theorem strictlyNonexpansive_iff_norm_sub_lt (T : α → β) :
    StrictlyNonexpansive T ↔ ∀ x y, x ≠ y → ‖T x - T y‖ < ‖x - y‖ := by
  simpa only [dist_eq_norm] using strictlyNonexpansive_iff_dist_lt T

/-- A strictly nonexpansive map strictly decreases the norm of the difference between
distinct inputs. -/
theorem StrictlyNonexpansive.norm_sub_lt (h : StrictlyNonexpansive T) (x y : α) (hxy : x ≠ y) :
    ‖T x - T y‖ < ‖x - y‖ :=
  (strictlyNonexpansive_iff_norm_sub_lt T).1 h x y hxy

end

variable {H : Type u} [NormedAddCommGroup H]

/-- `T : D → H` is firmly nonexpansive when it satisfies the residual
inequality on the subtype domain `D`. -/
def IsFirmlyNonexpansiveOn {D : Set H} (T : D → H) : Prop :=
  ∀ x y : D,
    ‖T x - T y‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 - ‖((x : H) - T x) - ((y : H) - T y)‖ ^ 2

/-- `IsFirmlyNonexpansiveOn` unfolds to its defining residual
inequality. -/
theorem isFirmlyNonexpansiveOn_iff {D : Set H} {T : D → H} :
    IsFirmlyNonexpansiveOn T ↔
      ∀ x y : D,
        ‖T x - T y‖ ^ 2 ≤
          ‖(x : H) - y‖ ^ 2 - ‖((x : H) - T x) - ((y : H) - T y)‖ ^ 2 := by
  rfl

/-- An ambient self-map is firmly nonexpansive on `D` when its
restriction to `D` is firmly nonexpansive. -/
def FirmlyNonexpansiveOn (D : Set H) (T : H → H) : Prop :=
  IsFirmlyNonexpansiveOn (fun x : D ↦ T x)

/-- A self-map is firmly nonexpansive when it satisfies the residual inequality on the
whole space. -/
abbrev FirmlyNonexpansiveOn.univ (T : H → H) : Prop :=
  FirmlyNonexpansiveOn (Set.univ : Set H) T

/-- Firm nonexpansiveness on the restriction to `D` is equivalent to bounding the sum of
the squared output distance and squared residual distance by the squared input distance. -/
-- Proof sketch: rewrite the subtype residual inequality in ambient coordinates and rearrange.
theorem firmlyNonexpansiveOn_iff {D : Set H} {T : H → H} :
    FirmlyNonexpansiveOn D T ↔
      ∀ x ∈ D, ∀ y ∈ D,
        ‖T x - T y‖ ^ 2 + ‖(x - T x) - (y - T y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  constructor
  · intro h x hx y hy
    have hxy :
        ‖T x - T y‖ ^ 2 ≤ ‖x - y‖ ^ 2 - ‖(x - T x) - (y - T y)‖ ^ 2 := by
      simpa using h ⟨x, hx⟩ ⟨y, hy⟩
    nlinarith
  · intro h x y
    have hxy :
        ‖T x - T y‖ ^ 2 + ‖((x : H) - T x) - ((y : H) - T y)‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := by
      simpa using h x x.2 y y.2
    nlinarith

/-- `T : D → H` is strictly nonexpansive when it strictly decreases
distances between distinct points of `D`. -/
def IsStrictlyNonexpansiveOn {D : Set H} (T : D → H) : Prop :=
  ∀ x y : D, x ≠ y → ‖T x - T y‖ < ‖(x : H) - y‖

/-- `IsStrictlyNonexpansiveOn` unfolds to its defining strict
distance inequality. -/
theorem isStrictlyNonexpansiveOn_iff {D : Set H} {T : D → H} :
    IsStrictlyNonexpansiveOn T ↔
      ∀ x y : D, x ≠ y → ‖T x - T y‖ < ‖(x : H) - y‖ := by
  rfl

/-- An ambient self-map is strictly nonexpansive on `D` when its
restriction to `D` is strictly nonexpansive. -/
def StrictlyNonexpansiveOn (D : Set H) (T : H → H) : Prop :=
  IsStrictlyNonexpansiveOn (fun x : D ↦ T x)

/-- For an ambient self-map, strict nonexpansiveness on the restriction to `D` is equivalent to
the displayed ambient inequality on `D`. -/
-- Proof sketch: rewrite the subtype inequality in ambient coordinates.
theorem strictlyNonexpansiveOn_iff {D : Set H} {T : H → H} :
    StrictlyNonexpansiveOn D T ↔
      ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ‖T x - T y‖ < ‖x - y‖ := by
  constructor
  · intro h x hx y hy hxy
    have hxy' : (⟨x, hx⟩ : D) ≠ ⟨y, hy⟩ := fun hEq ↦ hxy (congrArg Subtype.val hEq)
    simpa using h ⟨x, hx⟩ ⟨y, hy⟩ hxy'
  · intro h x y hxy
    have hxy' : (x : H) ≠ y := fun hEq ↦ hxy (Subtype.ext hEq)
    simpa using h x x.2 y y.2 hxy'

/-- `T : D → H` is firmly quasinonexpansive when the firm distance estimate
holds against every fixed point in `D`. -/
def IsFirmlyQuasinonexpansiveOn {D : Set H} (T : D → H) : Prop :=
  ∀ x y : D, T y = (y : H) →
    ‖T x - y‖ ^ 2 + ‖(x : H) - T x‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2

/-- `IsFirmlyQuasinonexpansiveOn` unfolds to its defining inequality
against subtype fixed points. -/
theorem isFirmlyQuasinonexpansiveOn_iff {D : Set H} {T : D → H} :
    IsFirmlyQuasinonexpansiveOn T ↔
      ∀ x y : D, T y = (y : H) →
        ‖T x - y‖ ^ 2 + ‖(x : H) - T x‖ ^ 2 ≤ ‖(x : H) - y‖ ^ 2 := by
  rfl

/-- An ambient self-map is firmly quasinonexpansive on `D` when its
restriction to `D` is firmly quasinonexpansive. -/
def FirmlyQuasinonexpansiveOn (D : Set H) (T : H → H) : Prop :=
  IsFirmlyQuasinonexpansiveOn (fun x : D ↦ T x)

/-- Firm quasinonexpansiveness on `D` is equivalent to the squared distance estimate
against each fixed point in `D`, including the squared displacement of the input. -/
-- Proof sketch: convert fixed points in `D` into fixed points of the subtype restriction.
theorem firmlyQuasinonexpansiveOn_iff {D : Set H} {T : H → H} :
    FirmlyQuasinonexpansiveOn D T ↔
      ∀ x ∈ D, ∀ y ∈ fixedPointSetOn D T,
        ‖T x - y‖ ^ 2 + ‖T x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  constructor
  · intro h x hx y hy
    rcases mem_fixedPointSetOn_iff.mp hy with ⟨hyD, hyfix⟩
    simpa [norm_sub_rev] using h ⟨x, hx⟩ ⟨y, hyD⟩ hyfix
  · intro h x y hy
    have hy' : (y : H) ∈ fixedPointSetOn D T := by
      exact mem_fixedPointSetOn_iff.mpr ⟨y.2, hy⟩
    simpa [norm_sub_rev] using h x x.2 y hy'

/-- A self-map is firmly quasinonexpansive when it is firmly quasinonexpansive on the whole
space. -/
def FirmlyQuasinonexpansive (T : H → H) : Prop :=
  FirmlyQuasinonexpansiveOn (Set.univ : Set H) T

/-- Unfolding `FirmlyQuasinonexpansive` recovers the whole-space restriction formulation. -/
@[simp] theorem firmlyQuasinonexpansive_iff_firmlyQuasinonexpansiveOn_univ {T : H → H} :
    FirmlyQuasinonexpansive T ↔ FirmlyQuasinonexpansiveOn (Set.univ : Set H) T := by
  rfl

/-- On the whole space, firm quasinonexpansiveness is exactly the standard fixed-point inequality
`‖T x - y‖² + ‖T x - x‖² ≤ ‖x - y‖²` against fixed points `y` of `T`. -/
theorem firmlyQuasinonexpansive_iff {T : H → H} :
    FirmlyQuasinonexpansive T ↔
      ∀ x y : H, T y = y → ‖T x - y‖ ^ 2 + ‖T x - x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  constructor
  · intro h x y hy
    change IsFirmlyQuasinonexpansiveOn (fun z : Set.univ ↦ T z) at h
    simpa [norm_sub_rev] using h ⟨x, by simp⟩ ⟨y, by simp⟩ hy
  · intro h
    change IsFirmlyQuasinonexpansiveOn (fun z : Set.univ ↦ T z)
    intro x y hy
    simpa [norm_sub_rev] using h (x : H) (y : H) hy

/-- `T : D → H` is quasinonexpansive when it does not increase distance to any
fixed point in `D`. -/
def IsQuasinonexpansiveOn {D : Set H} (T : D → H) : Prop :=
  ∀ x y : D, T y = (y : H) → ‖T x - y‖ ≤ ‖(x : H) - y‖

/-- `IsQuasinonexpansiveOn` unfolds to its defining distance
inequality against subtype fixed points. -/
theorem isQuasinonexpansiveOn_iff {D : Set H} {T : D → H} :
    IsQuasinonexpansiveOn T ↔
      ∀ x y : D, T y = (y : H) → ‖T x - y‖ ≤ ‖(x : H) - y‖ := by
  rfl

/-- An ambient self-map is quasinonexpansive on `D` when its
restriction to `D` is quasinonexpansive. -/
def QuasinonexpansiveOn (D : Set H) (T : H → H) : Prop :=
  IsQuasinonexpansiveOn (fun x : D ↦ T x)

/-- Quasinonexpansiveness on `D` is equivalent to weak decrease of the distance to
each fixed point in `D`. -/
-- Proof sketch: convert fixed points in `D` into fixed points of the subtype restriction.
theorem quasinonexpansiveOn_iff {D : Set H} {T : H → H} :
    QuasinonexpansiveOn D T ↔
      ∀ x ∈ D, ∀ y ∈ fixedPointSetOn D T, ‖T x - y‖ ≤ ‖x - y‖ := by
  constructor
  · intro h x hx y hy
    rcases mem_fixedPointSetOn_iff.mp hy with ⟨hyD, hyfix⟩
    simpa using h ⟨x, hx⟩ ⟨y, hyD⟩ hyfix
  · intro h x y hy
    have hy' : (y : H) ∈ fixedPointSetOn D T := by
      exact mem_fixedPointSetOn_iff.mpr ⟨y.2, hy⟩
    simpa using h x x.2 y hy'

/-- A firmly quasinonexpansive self-map is quasinonexpansive on the whole space. -/
theorem FirmlyQuasinonexpansive.quasinonexpansiveOn_univ
    (S : H → H) (hS : FirmlyQuasinonexpansive S) :
    QuasinonexpansiveOn (Set.univ : Set H) S := by
  rw [quasinonexpansiveOn_iff]
  intro x _ y hy
  have hyfix := (mem_fixedPointSetOn_iff.mp hy).2
  have hsq := (firmlyQuasinonexpansive_iff.mp hS) x y hyfix
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_trans (le_add_of_nonneg_right (sq_nonneg ‖S x - x‖)) hsq)

/-- The common fixed-point set of a sequence of firmly quasinonexpansive self-maps is closed. -/
theorem FirmlyQuasinonexpansive.isClosed_iInter_fixedPoints
    (T : ℕ → H → H) (hT : ∀ n, FirmlyQuasinonexpansive (T n)) :
    IsClosed (⋂ n, Function.fixedPoints (T n)) := by
  apply isClosed_iInter
  intro n
  have hqne := quasinonexpansiveOn_iff.mp
    (FirmlyQuasinonexpansive.quasinonexpansiveOn_univ (T n) (hT n))
  rw [← closure_subset_iff_isClosed]
  intro y hy
  rw [Function.mem_fixedPoints_iff]
  by_contra hy_ne
  have hpos : 0 < dist (T n y) y := dist_pos.mpr hy_ne
  obtain ⟨z, hz, hclose⟩ :=
    (Metric.mem_closure_iff.mp hy) (dist (T n y) y / 2) (by linarith)
  have hzfix : z ∈ fixedPointSetOn (Set.univ : Set H) (T n) :=
    mem_fixedPointSetOn_iff.mpr ⟨Set.mem_univ z, Function.mem_fixedPoints_iff.mp hz⟩
  have hstep : dist (T n y) z ≤ dist y z := by
    simpa only [dist_eq_norm] using hqne y (Set.mem_univ y) z hzfix
  have htriangle := dist_triangle (T n y) z y
  rw [dist_comm z y] at htriangle
  linarith

/-- A `1`-Lipschitz map on `D` is quasinonexpansive there. -/
theorem LipschitzOnWith.quasinonexpansiveOn {D : Set H} {T : H → H}
    (hT : LipschitzOnWith 1 T D) :
    QuasinonexpansiveOn D T := by
  rw [quasinonexpansiveOn_iff]
  intro x hx y hy
  rcases mem_fixedPointSetOn_iff.mp hy with ⟨hyD, hyfixed⟩
  have hxy : ‖T x - y‖ ≤ (1 : ℝ) * ‖x - y‖ := by
    simpa [hyfixed, dist_eq_norm] using hT.dist_le_mul x hx y hyD
  simpa using hxy

/-- `T : D → H` is strictly quasinonexpansive when every non-fixed point of
`D` moves strictly closer to each fixed point in `D`. -/
def IsStrictlyQuasinonexpansiveOn {D : Set H} (T : D → H) : Prop :=
  ∀ x y : D, T y = (y : H) → T x ≠ (x : H) → ‖T x - y‖ < ‖(x : H) - y‖

/-- `IsStrictlyQuasinonexpansiveOn` unfolds to its defining strict
inequality against subtype fixed points. -/
theorem isStrictlyQuasinonexpansiveOn_iff {D : Set H} {T : D → H} :
    IsStrictlyQuasinonexpansiveOn T ↔
      ∀ x y : D, T y = (y : H) → T x ≠ (x : H) → ‖T x - y‖ < ‖(x : H) - y‖ := by
  rfl

/-- An ambient self-map is strictly quasinonexpansive on `D` when its
restriction to `D` is strictly quasinonexpansive. -/
def StrictlyQuasinonexpansiveOn (D : Set H) (T : H → H) : Prop :=
  IsStrictlyQuasinonexpansiveOn (fun x : D ↦ T x)

/-- Strict quasinonexpansiveness on `D` is equivalent to strict decrease of the distance to
each fixed point in `D` whenever the input in `D` is nonfixed. -/
-- Proof sketch: the subtype condition `T x ≠ x` is the same as ambient non-membership in the
-- fixed-point set.
theorem strictlyQuasinonexpansiveOn_iff {D : Set H} {T : H → H} :
    StrictlyQuasinonexpansiveOn D T ↔
      ∀ x ∈ D \ fixedPointSetOn D T, ∀ y ∈ fixedPointSetOn D T, ‖T x - y‖ < ‖x - y‖ := by
  constructor
  · intro h x hx y hy
    rcases mem_fixedPointSetOn_iff.mp hy with ⟨hyD, hyfix⟩
    have hxnot : T x ≠ x := by
      intro hfix
      exact hx.2 <| mem_fixedPointSetOn_iff.mpr ⟨hx.1, hfix⟩
    simpa using h ⟨x, hx.1⟩ ⟨y, hyD⟩ hyfix hxnot
  · intro h x y hy hnot
    have hx : (x : H) ∈ D \ fixedPointSetOn D T := by
      refine ⟨x.2, ?_⟩
      intro hxfix
      exact hnot <| mem_fixedPointSetOn_iff.mp hxfix |>.2
    have hy' : (y : H) ∈ fixedPointSetOn D T := by
      exact mem_fixedPointSetOn_iff.mpr ⟨y.2, hy⟩
    simpa using h x hx y hy'

/-- A strictly quasinonexpansive self-map on `D` is quasinonexpansive there. -/
theorem StrictlyQuasinonexpansiveOn.quasinonexpansiveOn {D : Set H} {T : H → H}
    (hT : StrictlyQuasinonexpansiveOn D T) :
    QuasinonexpansiveOn D T := by
  rw [quasinonexpansiveOn_iff]
  rw [strictlyQuasinonexpansiveOn_iff] at hT
  intro x hx y hy
  by_cases hxFixed : x ∈ fixedPointSetOn D T
  · rw [mem_fixedPointSetOn_iff] at hxFixed
    rcases hxFixed with ⟨_, hxEq⟩
    simp [hxEq]
  · exact le_of_lt (hT x ⟨hx, hxFixed⟩ y hy)

/-- A common fixed point of `T₁` and `T₂` is fixed by the
composition `T₁ ∘ T₂`. -/
private lemma comp_mem_fixedPointSetOn_of_mem_inter
    {α : Type u} {D : Set α} {T₁ T₂ : α → α} {x : α} (hx : x ∈ fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂) :
    x ∈ fixedPointSetOn D (T₁ ∘ T₂) := by
  -- Unpack the two fixed-point conditions and rewrite the composition directly.
  rcases hx with ⟨hx₁, hx₂⟩
  rw [mem_fixedPointSetOn_iff] at hx₁ hx₂ ⊢
  rcases hx₁ with ⟨hxD, hxT₁⟩
  rcases hx₂ with ⟨_, hxT₂⟩
  constructor
  · exact hxD
  · simp [Function.comp, hxT₁, hxT₂]


section

variable {D : Set H} {T₁ T₂ : H → H}

/-- The two quasinonexpansive inequalities combine to bound the
distance to a common fixed point after applying `T₁ ∘ T₂`. -/
private lemma norm_comp_le_of_common_fixed
    (hT₂_maps : MapsTo T₂ D D)
    (hT₁_qne : QuasinonexpansiveOn D T₁) (hT₂_qne : QuasinonexpansiveOn D T₂)
    {x y : H} (hx : x ∈ D) (hy₁ : y ∈ fixedPointSetOn D T₁) (hy₂ : y ∈ fixedPointSetOn D T₂) :
    ‖(T₁ ∘ T₂) x - y‖ ≤ ‖x - y‖ := by
  -- Apply quasinonexpansiveness first to `T₁` at `T₂ x`, then to `T₂` at `x`.
  rw [quasinonexpansiveOn_iff] at hT₁_qne hT₂_qne
  calc
    ‖(T₁ ∘ T₂) x - y‖ = ‖T₁ (T₂ x) - y‖ := rfl
    _ ≤ ‖T₂ x - y‖ := hT₁_qne (T₂ x) (hT₂_maps hx) y hy₁
    _ ≤ ‖x - y‖ := hT₂_qne x hx y hy₂

/-- If two quasinonexpansive maps share a fixed point in `D`, the inner map preserves `D`, and
at least one map is strictly quasinonexpansive, each fixed point in `D` of their composition
is fixed by both maps. -/
private lemma mem_inter_fixedPointSetOn_of_mem_comp_of_one_strict
    (hT₂_maps : MapsTo T₂ D D)
    (hT₁_qne : QuasinonexpansiveOn D T₁) (hT₂_qne : QuasinonexpansiveOn D T₂)
    (hFix : (fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂).Nonempty)
    (hstrict :
      StrictlyQuasinonexpansiveOn D T₁ ∨ StrictlyQuasinonexpansiveOn D T₂)
    {x : H} (hx : x ∈ fixedPointSetOn D (T₁ ∘ T₂)) :
    x ∈ fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂ := by
  -- Extract the composition fixed-point equation and choose a common fixed point `y`.
  rw [mem_fixedPointSetOn_iff] at hx
  rcases hx with ⟨hxD, hxcomp⟩
  rcases hFix with ⟨y, hy⟩
  rcases hy with ⟨hy₁, hy₂⟩
  rw [quasinonexpansiveOn_iff] at hT₁_qne hT₂_qne
  have hcomp_le : ‖(T₁ ∘ T₂) x - y‖ ≤ ‖T₂ x - y‖ := by
    -- The first inequality in the chain comes from quasinonexpansiveness of `T₁`.
    simpa [Function.comp] using hT₁_qne (T₂ x) (hT₂_maps hxD) y hy₁
  have hT₂_le : ‖T₂ x - y‖ ≤ ‖x - y‖ := hT₂_qne x hxD y hy₂
  have hcomp_eq_norm : ‖(T₁ ∘ T₂) x - y‖ = ‖x - y‖ := by
    -- Rewrite the left endpoint of the chain using `(T₁ ∘ T₂) x = x`.
    simpa [Function.comp] using congrArg (fun z ↦ ‖z - y‖) hxcomp
  have hT₂_ge : ‖x - y‖ ≤ ‖T₂ x - y‖ := by
    -- Equality at the chain endpoints forces the middle term to have the same norm.
    calc
      ‖x - y‖ = ‖(T₁ ∘ T₂) x - y‖ := by simpa [Function.comp, hxcomp] using hcomp_eq_norm.symm
      _ ≤ ‖T₂ x - y‖ := hcomp_le
  have hT₂_eq : ‖T₂ x - y‖ = ‖x - y‖ := le_antisymm hT₂_le hT₂_ge
  have hcomp_ge : ‖T₂ x - y‖ ≤ ‖(T₁ ∘ T₂) x - y‖ := by
    -- The same endpoint equality also forces equality in the first inequality.
    calc
      ‖T₂ x - y‖ ≤ ‖x - y‖ := hT₂_le
      _ = ‖(T₁ ∘ T₂) x - y‖ := by simpa [Function.comp, hxcomp] using hcomp_eq_norm.symm
  have hcomp_eq_mid : ‖(T₁ ∘ T₂) x - y‖ = ‖T₂ x - y‖ := le_antisymm hcomp_le hcomp_ge
  rcases hstrict with hT₁_strict | hT₂_strict
  · rw [strictlyQuasinonexpansiveOn_iff] at hT₁_strict
    have hT₂x_fixed₁ : T₂ x ∈ fixedPointSetOn D T₁ := by
      -- If `T₂ x` were not fixed by `T₁`, strict quasinonexpansiveness of `T₁` would contradict
      -- equality in the first step of the chain.
      by_contra hnot
      have hlt : ‖T₁ (T₂ x) - y‖ < ‖T₂ x - y‖ := by
        exact hT₁_strict (T₂ x) ⟨hT₂_maps hxD, hnot⟩ y hy₁
      have hlt' : ‖(T₁ ∘ T₂) x - y‖ < ‖T₂ x - y‖ := by
        simpa [Function.comp] using hlt
      rw [hcomp_eq_mid] at hlt'
      exact lt_irrefl _ hlt'
    rw [mem_fixedPointSetOn_iff] at hT₂x_fixed₁
    rcases hT₂x_fixed₁ with ⟨_, hT₁T₂x⟩
    have hxT₂ : T₂ x = x := by
      -- Once `T₂ x` is fixed by `T₁`, the composition equation collapses to `T₂ x = x`.
      calc
        T₂ x = T₁ (T₂ x) := hT₁T₂x.symm
        _ = x := by simpa [Function.comp] using hxcomp
    have hx₂ : x ∈ fixedPointSetOn D T₂ := by
      rw [mem_fixedPointSetOn_iff]
      exact ⟨hxD, hxT₂⟩
    have hx₁ : x ∈ fixedPointSetOn D T₁ := by
      -- Rewrite the composition fixed-point equation using `T₂ x = x`.
      rw [mem_fixedPointSetOn_iff]
      constructor
      · exact hxD
      · simpa [Function.comp, hxT₂] using hxcomp
    exact ⟨hx₁, hx₂⟩
  · rw [strictlyQuasinonexpansiveOn_iff] at hT₂_strict
    have hx₂ : x ∈ fixedPointSetOn D T₂ := by
      -- If `x` were not fixed by `T₂`, strict quasinonexpansiveness of `T₂` would contradict
      -- equality in the second step of the chain.
      by_contra hnot
      have hlt : ‖T₂ x - y‖ < ‖x - y‖ := hT₂_strict x ⟨hxD, hnot⟩ y hy₂
      rw [hT₂_eq] at hlt
      exact lt_irrefl _ hlt
    rw [mem_fixedPointSetOn_iff] at hx₂
    rcases hx₂ with ⟨_, hxT₂⟩
    have hx₁ : x ∈ fixedPointSetOn D T₁ := by
      -- After proving `T₂ x = x`, the composition fixed-point equation reduces to `T₁ x = x`.
      rw [mem_fixedPointSetOn_iff]
      constructor
      · exact hxD
      · simpa [Function.comp, hxT₂] using hxcomp
    exact ⟨hx₁, ⟨hxD, hxT₂⟩⟩

/-- If the inner map preserves `D` and both factors are strictly quasinonexpansive on `D`,
their composition moves each nonfixed point of `D` strictly closer to each common fixed point. -/
private lemma norm_comp_lt_of_not_mem_comp_fixed
    (hT₂_maps : MapsTo T₂ D D)
    (hT₁_qne : QuasinonexpansiveOn D T₁)
    (hT₁_strict : StrictlyQuasinonexpansiveOn D T₁)
    (hT₂_strict : StrictlyQuasinonexpansiveOn D T₂)
    {x y : H} (hx : x ∈ D \ fixedPointSetOn D (T₁ ∘ T₂))
    (hy : y ∈ fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂) :
    ‖(T₁ ∘ T₂) x - y‖ < ‖x - y‖ := by
  -- Split on whether `x` is already fixed by `T₂`, to identify which factor gives the strict inequality.
  rw [quasinonexpansiveOn_iff] at hT₁_qne
  rw [strictlyQuasinonexpansiveOn_iff] at hT₁_strict hT₂_strict
  rcases hy with ⟨hy₁, hy₂⟩
  by_cases hx₂ : x ∈ fixedPointSetOn D T₂
  · have hx₁_not : x ∉ fixedPointSetOn D T₁ := by
      -- If `x` were fixed by both factors, it would already be fixed by the composition.
      intro hx₁
      exact hx.2 (comp_mem_fixedPointSetOn_of_mem_inter ⟨hx₁, hx₂⟩)
    have hlt : ‖T₁ x - y‖ < ‖x - y‖ := hT₁_strict x ⟨hx.1, hx₁_not⟩ y hy₁
    rw [mem_fixedPointSetOn_iff] at hx₂
    rcases hx₂ with ⟨_, hxT₂⟩
    -- Replacing `T₂ x` by `x` reduces the composition to the strict `T₁` inequality.
    simpa [Function.comp, hxT₂] using hlt
  · have hlt₂ : ‖T₂ x - y‖ < ‖x - y‖ := hT₂_strict x ⟨hx.1, hx₂⟩ y hy₂
    have hle₁ : ‖(T₁ ∘ T₂) x - y‖ ≤ ‖T₂ x - y‖ := by
      -- The first map is only used quasinonexpansively in this branch.
      simpa [Function.comp] using hT₁_qne (T₂ x) (hT₂_maps hx.1) y hy₁
    exact lt_of_le_of_lt hle₁ hlt₂

-- Proof sketch: one inclusion is immediate from the definition of fixed points. For the reverse
-- inclusion, choose a common fixed point `y`; quasinonexpansiveness gives
-- `‖(T₁ ∘ T₂) x - y‖ ≤ ‖T₂ x - y‖ ≤ ‖x - y‖`, and the equality `(T₁ ∘ T₂) x = x` forces equality
-- throughout. The strict quasinonexpansiveness of at least one factor then shows first that
-- `x ∈ fixedPointSetOn D T₂` or `T₂ x ∈ fixedPointSetOn D T₁`, and hence `x` is fixed by both
-- maps.
/-- If `T₁` and `T₂` are quasinonexpansive self-maps of `D` with a common
fixed point, and at least one of them is strictly quasinonexpansive, then the fixed points of the
composition `T₁ ∘ T₂` are exactly the common fixed points of `T₁` and `T₂` in `D`. -/
theorem fixedPointSetOn_comp_eq_inter_of_one_strictlyQuasinonexpansive
    (_hT₁_maps : MapsTo T₁ D D) (hT₂_maps : MapsTo T₂ D D)
    (hT₁_qne : QuasinonexpansiveOn D T₁) (hT₂_qne : QuasinonexpansiveOn D T₂)
    (hFix : (fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂).Nonempty)
    (hstrict :
      StrictlyQuasinonexpansiveOn D T₁ ∨ StrictlyQuasinonexpansiveOn D T₂) :
    fixedPointSetOn D (T₁ ∘ T₂) = fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂ := by
  -- Prove the two set inclusions separately, using the common fixed point to compare norms.
  apply Set.Subset.antisymm
  · intro x hx
    exact mem_inter_fixedPointSetOn_of_mem_comp_of_one_strict
      hT₂_maps hT₁_qne hT₂_qne hFix hstrict hx
  · intro x hx
    exact comp_mem_fixedPointSetOn_of_mem_inter hx

-- Proof sketch: let `y ∈ fixedPointSetOn D (T₁ ∘ T₂)`. By the fixed-point set equality, `y` is a common fixed point
-- of `T₁` and `T₂`. Then quasinonexpansiveness of `T₁` at `T₂ x` and of `T₂` at `x` gives
-- `‖(T₁ ∘ T₂) x - y‖ ≤ ‖T₂ x - y‖ ≤ ‖x - y‖`.
/-- The composition `T₁ ∘ T₂` of two quasinonexpansive self-maps of `D` with a common fixed
point is a quasinonexpansive self-map of `D` if at least one factor is strictly quasinonexpansive. -/
theorem QuasinonexpansiveOn.comp_of_one_strict
    (hT₁_maps : MapsTo T₁ D D) (hT₂_maps : MapsTo T₂ D D)
    (hT₁_qne : QuasinonexpansiveOn D T₁) (hT₂_qne : QuasinonexpansiveOn D T₂)
    (hFix : (fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂).Nonempty)
    (hstrict :
      StrictlyQuasinonexpansiveOn D T₁ ∨ StrictlyQuasinonexpansiveOn D T₂) :
    MapsTo (T₁ ∘ T₂) D D ∧ QuasinonexpansiveOn D (T₁ ∘ T₂) := by
  -- Rewrite fixed points of the composition as common fixed points, then apply the two-step norm
  -- estimate packaged in `norm_comp_le_of_common_fixed`.
  constructor
  · exact Set.MapsTo.comp hT₁_maps hT₂_maps
  · rw [quasinonexpansiveOn_iff]
    intro x hx y hy
    have hy' : y ∈ fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂ := by
      rw [fixedPointSetOn_comp_eq_inter_of_one_strictlyQuasinonexpansive
        hT₁_maps hT₂_maps hT₁_qne hT₂_qne hFix hstrict] at hy
      exact hy
    exact norm_comp_le_of_common_fixed hT₂_maps hT₁_qne hT₂_qne hx hy'.1 hy'.2

-- Proof sketch: let `y ∈ fixedPointSetOn D (T₁ ∘ T₂)`. By the fixed-point set equality, `y` is fixed by both `T₁`
-- and `T₂`. If `x ∉ fixedPointSetOn D T₂`, apply strict quasinonexpansiveness of `T₂` and then
-- quasinonexpansiveness of `T₁`. If `x ∈ fixedPointSetOn D T₂`, then `x ∉ fixedPointSetOn D T₁`
-- because otherwise `x` would already be fixed by `T₁ ∘ T₂`; now strict quasinonexpansiveness of
-- `T₁` yields the desired strict inequality.
/-- If both `T₁` and `T₂` are strictly quasinonexpansive self-maps of `D`
with a common fixed point, then their composition `T₁ ∘ T₂` is a strictly quasinonexpansive
self-map of `D`. -/
theorem strictlyQuasinonexpansiveOn_comp
    (hT₁_maps : MapsTo T₁ D D) (hT₂_maps : MapsTo T₂ D D)
    (hFix : (fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂).Nonempty)
    (hT₁_strict : StrictlyQuasinonexpansiveOn D T₁)
    (hT₂_strict : StrictlyQuasinonexpansiveOn D T₂) :
    MapsTo (T₁ ∘ T₂) D D ∧ StrictlyQuasinonexpansiveOn D (T₁ ∘ T₂) := by
  -- Identify fixed points of the composition with common fixed points and then split on whether
  -- the current point is fixed by `T₂`.
  have hT₁_qne : QuasinonexpansiveOn D T₁ :=
    StrictlyQuasinonexpansiveOn.quasinonexpansiveOn hT₁_strict
  have hT₂_qne : QuasinonexpansiveOn D T₂ :=
    StrictlyQuasinonexpansiveOn.quasinonexpansiveOn hT₂_strict
  constructor
  · exact Set.MapsTo.comp hT₁_maps hT₂_maps
  · rw [strictlyQuasinonexpansiveOn_iff]
    intro x hx y hy
    have hy' : y ∈ fixedPointSetOn D T₁ ∩ fixedPointSetOn D T₂ := by
      rw [fixedPointSetOn_comp_eq_inter_of_one_strictlyQuasinonexpansive
        hT₁_maps hT₂_maps hT₁_qne hT₂_qne hFix (.inl hT₁_strict)] at hy
      exact hy
    exact norm_comp_lt_of_not_mem_comp_fixed hT₂_maps hT₁_qne hT₁_strict hT₂_strict hx hy'

end
