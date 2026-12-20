/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import ReasLib.LinearAlgebra.AffineMap
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Semicontinuity.Lindelof
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.GammaZero
import ReasLib.Analysis.Convex.EpigraphProjection
import ReasLib.Analysis.Convex.Continuous
import ReasLib.Analysis.Convex.SupportProjection
import all ReasLib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Baire.CompleteMetrizable
public import ReasLib.Topology.Semicontinuity.EReal
import ReasLib.Data.Real.Positive
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Affine minorants of convex functions

The affine minorants on a set are restrictions of ambient affine maps that lie below
the function. Contact at every point recovers the function as their pointwise
supremum, and a countable subfamily suffices when the family has the function as its
least upper bound. For real-valued convex functions in finite dimension, supporting
affine maps exist at intrinsic interior points.

A proper lower semicontinuous convex function on a real normed space has a continuous
affine minorant and hence a real lower bound on each bounded set. In Hilbert spaces
the module also treats prescribed slopes and supporting minorants at interior points
of the effective domain.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, second edition (2017), Chapters 9 and 12.
-/

@[expose] public section

open Function Set

universe u

/-- The family of affine minorants of `φ` on `s`, given by restrictions of ambient
linear maps plus constants. -/
def affineMinorantsOn {E : Type u} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (φ : E → ℝ) : Set (s → ℝ) :=
  {g | g ≤ s.domRestrict φ ∧ ∃ l : E →ₗ[ℝ] ℝ, ∃ c : ℝ, g = s.domRestrict l + const s c}

/-- A function on `s` belongs to `affineMinorantsOn s φ` exactly when it lies below
`φ` on `s` and is the restriction of a linear map plus a constant. -/
lemma mem_affineMinorantsOn {E : Type u} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {φ : E → ℝ} {g : s → ℝ} :
    g ∈ affineMinorantsOn s φ ↔
      g ≤ s.domRestrict φ ∧ ∃ l : E →ₗ[ℝ] ℝ, ∃ c : ℝ, g = s.domRestrict l + const s c := by
  rfl

/-- If every point of `s` has a touching affine minorant, the family of affine
minorants is nonempty and its pointwise supremum is the restriction of `φ` to `s`. -/
lemma affineMinorantsOn_nonempty_and_sSup_eq_of_forall_contact {E : Type u}
    [AddCommGroup E] [Module ℝ E] {s : Set E} {φ : E → ℝ}
    (hcontact : ∀ x₀ : s, ∃ g ∈ affineMinorantsOn s φ, g x₀ = φ x₀) :
    (affineMinorantsOn s φ).Nonempty ∧
      sSup (affineMinorantsOn s φ) = s.domRestrict φ := by
  have hne : (affineMinorantsOn s φ).Nonempty := by
    by_cases hs : Nonempty s
    · rcases hs with ⟨x⟩
      rcases hcontact x with ⟨g, hg, -⟩
      exact ⟨g, hg⟩
    · have hs_empty : IsEmpty s := not_nonempty_iff.mp hs
      refine ⟨s.domRestrict (0 : E →ₗ[ℝ] ℝ) + const s 0, ?_⟩
      refine mem_affineMinorantsOn.2 ?_
      refine ⟨?_, 0, 0, rfl⟩
      intro x
      exact (hs_empty.false x).elim
  refine ⟨hne, ?_⟩
  ext x
  rw [sSup_apply_eq_sSup_image]
  apply le_antisymm
  · exact csSup_le (image_nonempty.mpr hne) fun z hz ↦ by
      rcases hz with ⟨g, hg, rfl⟩
      exact (mem_affineMinorantsOn.mp hg).1 x
  · rcases hcontact x with ⟨g, hg, hx⟩
    change φ x ≤ _
    rw [← hx]
    exact le_csSup ((monotone_eval x).map_bddAbove
      ⟨s.domRestrict φ, fun f hf y ↦ (mem_affineMinorantsOn.mp hf).1 y⟩)
      ⟨g, hg, rfl⟩

/-- An affine minorant on a subset of a finite-dimensional real normed space is
lower semicontinuous on the subtype. -/
lemma lowerSemicontinuous_of_mem_affineMinorantsOn {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} {φ : E → ℝ} {g : s → ℝ}
    (hg : g ∈ affineMinorantsOn s φ) :
    LowerSemicontinuous g := by
  rcases mem_affineMinorantsOn.mp hg with ⟨-, l, c, rfl⟩
  exact Continuous.lowerSemicontinuous
    (((LinearMap.continuous_of_finiteDimensional l).comp continuous_subtype_val).add
      continuous_const)

/-- A nonempty family of affine minorants with least upper bound `φ` on `s` admits
a sequence with the same supremum when `s` is hereditarily Lindelöf and the ambient
real normed space is finite-dimensional. -/
lemma exists_seq_affineMinorantsOn_of_isLUB {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E} [HereditarilyLindelofSpace s]
    {φ : E → ℝ} (hne : (affineMinorantsOn s φ).Nonempty)
    (hIsLUB : IsLUB (affineMinorantsOn s φ) (s.domRestrict φ)) :
    ∃ g : ℕ → s → ℝ, (∀ n : ℕ, g n ∈ affineMinorantsOn s φ) ∧
      ⨆ n, g n = s.domRestrict φ := by
  obtain ⟨F', hF'sub, hF'count, hF'lub⟩ :=
    exists_countable_lowerSemicontinuous_isLUB
      (fun f hf ↦ lowerSemicontinuous_of_mem_affineMinorantsOn hf) hIsLUB
  rcases hne with ⟨g₀, hg₀⟩
  let F'' : Set (s → ℝ) := insert g₀ F'
  have hF''count : F''.Countable := hF'count.insert g₀
  have hF''lub : IsLUB F'' (s.domRestrict φ) := by
    simpa [F'', sup_eq_right.2 (hIsLUB.1 hg₀)] using hF'lub.insert g₀
  have hF''nonempty : F''.Nonempty := ⟨g₀, by simp [F'']⟩
  obtain ⟨g, hg_range⟩ := hF''count.exists_eq_range hF''nonempty
  refine ⟨g, ?_, ?_⟩
  · intro n
    have hgn : g n ∈ F'' := by
      rw [hg_range]
      exact mem_range_self n
    rcases hgn with rfl | hgn
    · exact hg₀
    · exact hF'sub hgn
  · have hsSup_eq : sSup F'' = s.domRestrict φ := hF''lub.csSup_eq hF''nonempty
    rw [hg_range, sSup_range] at hsSup_eq
    exact hsSup_eq

/-- A supporting slope inequality on `I` yields an affine minorant touching `φ` at `x₀`. -/
lemma exists_affineMinorant_touch_of_supportingSlope {I : Set ℝ} {φ : ℝ → ℝ}
    (x₀ : I) (t : ℝ)
    (hslope : ∀ y ∈ I, φ x₀ + t * (y - x₀) ≤ φ y) :
    ∃ g ∈ affineMinorantsOn I φ, g x₀ = φ x₀ := by
  let l : ℝ →ₗ[ℝ] ℝ := t • 1
  let g : I → ℝ := domRestrict I l + const I (φ x₀ - t * x₀)
  have hg : g ∈ affineMinorantsOn I φ := by
    refine mem_affineMinorantsOn.2 ?_
    refine ⟨?_, l, φ x₀ - t * x₀, rfl⟩
    intro y
    change l y + (φ x₀ - t * x₀) ≤ φ y
    have hl : l y = t * y := by simp [l]
    rw [hl]
    linarith [hslope y y.2]
  refine ⟨g, hg, ?_⟩
  have hl : l x₀ = t * x₀ := by simp [l]
  change l x₀ + (φ x₀ - t * x₀) = φ x₀
  rw [hl]
  ring

/-- A function on a convex real domain is convex if it admits a touching affine
minorant at every point. -/
lemma ConvexOn.of_forall_exists_affineMinorant_touch {I : Set ℝ} (hI_convex : Convex ℝ I) {φ : ℝ → ℝ}
    (hcontact : ∀ x₀ : I, ∃ g ∈ affineMinorantsOn I φ, g x₀ = φ x₀) :
    ConvexOn ℝ I φ := by
  rw [ConvexOn]
  refine ⟨hI_convex, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz_mem : a * x + b * y ∈ I := by
    simpa [smul_eq_mul] using hI_convex hx hy ha hb hab
  let z : I := ⟨a * x + b * y, hz_mem⟩
  rcases hcontact z with ⟨g, hg, hz⟩
  rcases mem_affineMinorantsOn.mp hg with ⟨hminor, l, c, rfl⟩
  have hx_le : l x + c ≤ φ x := hminor ⟨x, hx⟩
  have hy_le : l y + c ≤ φ y := hminor ⟨y, hy⟩
  have h_aff : l (a * x + b * y) + c = a * (l x + c) + b * (l y + c) := by
    have hl : l (a * x + b * y) = a * l x + b * l y := by
      calc
        l (a * x + b * y) = l (a • x + b • y) := by simp [smul_eq_mul]
        _ = l (a • x) + l (b • y) := by rw [map_add]
        _ = a • l x + b • l y := by rw [map_smul, map_smul]
        _ = a * l x + b * l y := by simp [smul_eq_mul]
    have hc : c = a * c + b * c := by
      have hmul := congrArg (fun r : ℝ ↦ c * r) hab
      simpa [mul_add, mul_comm, mul_left_comm, mul_assoc] using hmul.symm
    have hsum : a * (l x + c) + b * (l y + c) = a * l x + b * l y + c := by
      calc
        a * (l x + c) + b * (l y + c) = a * l x + b * l y + (a * c + b * c) := by ring
        _ = a * l x + b * l y + c := by rw [← hc]
    calc
      l (a * x + b * y) + c = a * l x + b * l y + c := by rw [hl]
      _ = a * (l x + c) + b * (l y + c) := hsum.symm
  calc
    φ (a * x + b * y) = l (a * x + b * y) + c := hz.symm
    _ = a * (l x + c) + b * (l y + c) := h_aff
    _ ≤ a * φ x + b * φ y :=
      add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)

/-- A function on `G` is an affine minorant of `φ` if and only if it is the restriction of
an ambient affine map bounded above by `φ` on `G`. -/
lemma mem_affineMinorantsOn_iff_exists_affineMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    {G : Set F} {φ : F → ℝ} {g : G → ℝ} :
    g ∈ affineMinorantsOn G φ ↔
      ∃ a : F →ᵃ[ℝ] ℝ, (∀ x ∈ G, a x ≤ φ x) ∧ ∀ x : G, a x = g x := by
  constructor
  · intro hg
    rcases mem_affineMinorantsOn.mp hg with ⟨hminor, l, c, rfl⟩
    let a : F →ᵃ[ℝ] ℝ := l.toAffineMap + AffineMap.const ℝ F c
    refine ⟨a, ?_, ?_⟩
    · intro x hx
      have h := hminor ⟨x, hx⟩
      simpa [a, Pi.add_apply, domRestrict] using h
    · intro x
      simp [a, Pi.add_apply, domRestrict]
  · rintro ⟨a, ha_lower, ha_eq⟩
    refine mem_affineMinorantsOn.mpr ⟨fun x ↦ ha_eq x ▸ ha_lower x x.2, a.linear, a 0, ?_⟩
    ext x
    rw [← ha_eq x]
    have hdecomp := congrArg (fun f : F → ℝ ↦ f x) a.decomp
    simpa [Pi.add_apply, domRestrict] using hdecomp

namespace ConvexOn

/-- Strict-epigraph separation gives an affine minorant on the interior of a convex domain
in a finite-dimensional real normed space, touching at a specified interior point. -/
private lemma affine_minorant_touching_on_interior_of_finiteDimensional
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Set F} {φ : F → ℝ} {m : F} (hm : m ∈ interior G) (hφ : ConvexOn ℝ G φ) :
    ∃ a : F →ᵃ[ℝ] ℝ, (∀ x ∈ interior G, a x ≤ φ x) ∧ a m = φ m := by
  let S : Set (F × ℝ) := {p | p.1 ∈ interior G ∧ φ p.1 < p.2}
  have hcont : ContinuousOn φ (interior G) := hφ.continuousOn_interior
  have hS_open_aux :
      IsOpen ((interior G ×ˢ (Set.univ : Set ℝ)) ∩
        (fun p : F × ℝ ↦ φ p.1 - p.2) ⁻¹' Set.Iio 0) := by
    -- continuity of `(x, t) ↦ φ x - t` on the product neighborhood makes the
    -- strict epigraph open.
    have hψ : ContinuousOn (fun p : F × ℝ ↦ φ p.1 - p.2)
        (interior G ×ˢ (Set.univ : Set ℝ)) := by
      intro p hp
      have hφp : ContinuousAt φ p.1 :=
        (hcont p.1 hp.1).continuousAt (isOpen_interior.mem_nhds hp.1)
      exact ((hφp.comp continuousAt_fst).sub continuousAt_snd).continuousWithinAt
    simpa using hψ.isOpen_inter_preimage (isOpen_interior.prod isOpen_univ) isOpen_Iio
  have hS_open : IsOpen S := by
    have hEq : S = ((interior G ×ˢ (Set.univ : Set ℝ)) ∩
        (fun p : F × ℝ ↦ φ p.1 - p.2) ⁻¹' Set.Iio 0) := by
      ext p
      simp [S, sub_lt_iff_lt_add']
    rw [hEq]
    exact hS_open_aux
  have hS_conv : Convex ℝ S := by
    simpa [S] using (hφ.subset interior_subset hφ.1.interior).convex_strict_epigraph
  have hq_not_mem : (m, φ m) ∉ S := by
    simp [S, hm]
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hS_conv hS_open hq_not_mem
  let c : ℝ := f (0, (1 : ℝ))
  let L : F →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ f (x, 0)
      map_add' := by
        intro x y
        simpa using f.map_add (x, (0 : ℝ)) (y, 0)
      map_smul' := by
        intro t x
        simpa using f.map_smul t (x, (0 : ℝ)) }
  have hsplit : ∀ x t, f (x, t) = L x + c * t := by
    intro x t
    rw [show (x, t) = (x, (0 : ℝ)) + (0, t) by simp, map_add]
    have hzero : f (0, t) = c * t := by
      calc
        f (0, t) = f (t • (0, (1 : ℝ))) := by simp
        _ = t * f (0, (1 : ℝ)) := by
          rw [map_smul]
          simp [smul_eq_mul]
        _ = c * t := by ring
    simp [L, hzero, c]
  have hc_pos : 0 < c := by
    -- evaluating the separator on the vertical ray above `(m, φ m)` forces the
    -- coefficient of the `ℝ`-coordinate to be positive.
    have hmem : (m, φ m + 1) ∈ S := by
      simp [S, hm, zero_lt_one]
    have hlt := hf (m, φ m + 1) hmem
    rw [hsplit m (φ m), hsplit m (φ m + 1)] at hlt
    linarith
  let aFun : F → ℝ := fun x ↦ φ m + (L m - L x) / c
  let aLinear : F →ₗ[ℝ] ℝ := (-(1 / c : ℝ)) • L
  let a : F →ᵃ[ℝ] ℝ :=
    { toFun := aFun
      linear := aLinear
      map_vadd' := by
        intro p v
        dsimp [aFun, aLinear]
        rw [map_add]
        field_simp [hc_pos.ne']
        ring }
  have ha_apply : ∀ x, a x = aFun x := by
    intro x
    rfl
  have ha_eq : a m = φ m := by
    rw [ha_apply]
    dsimp [aFun]
    ring_nf
  have ha_lower_interior : ∀ x ∈ interior G, a x ≤ φ x := by
    intro x hx
    by_contra hxa
    have hlt : φ x < aFun x := by
      rw [← ha_apply x]
      exact lt_of_not_ge hxa
    let ε : ℝ := (aFun x - φ x) / 2
    have hε : 0 < ε := by
      dsimp [ε]
      linarith
    have hmem : (x, φ x + ε) ∈ S := by
      refine ⟨hx, ?_⟩
      linarith
    have hsep : L m + c * φ m < L x + c * φ x + c * ε := by
      have hraw := hf (x, φ x + ε) hmem
      rw [hsplit m (φ m), hsplit x (φ x + ε)] at hraw
      linarith
    have hlt' : L x + c * φ x < L m + c * φ m := by
      have hmult := mul_lt_mul_of_pos_right hlt hc_pos
      dsimp [aFun] at hmult
      field_simp [hc_pos.ne'] at hmult
      linarith
    have hmid : L x + c * φ x + c * ε = (L m + c * φ m + (L x + c * φ x)) / 2 := by
      dsimp [ε, aFun]
      field_simp [hc_pos.ne']
      ring
    nlinarith [hlt', hsep, hmid]
  exact ⟨a, ha_lower_interior, ha_eq⟩

/-- A touching affine minorant at an interior point extends its lower bound to the whole
convex domain by the midpoint inequality. -/
private lemma affine_minorant_touching_of_mem_interior_of_finiteDimensional
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Set F} {φ : F → ℝ} {m : F} (hm : m ∈ interior G) (hφ : ConvexOn ℝ G φ) :
    ∃ a : F →ᵃ[ℝ] ℝ, (∀ x ∈ G, a x ≤ φ x) ∧ a m = φ m := by
  obtain ⟨a, ha_lower_interior, ha_eq⟩ :=
    affine_minorant_touching_on_interior_of_finiteDimensional hm hφ
  have ha_lower : ∀ x ∈ G, a x ≤ φ x := by
    intro x hx
    let y : F := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • m
    -- midpointing with the interior touching point moves any `x ∈ G` into
    -- `interior G`, where the local affine lower bound is already available.
    have hy : y ∈ interior G := by
      exact hφ.1.combo_self_interior_mem_interior hx hm
        (by positivity) (by positivity) (by norm_num)
    have hay : a y ≤ φ y := ha_lower_interior y hy
    have hφy : φ y ≤ (1 / 2 : ℝ) * φ x + (1 / 2 : ℝ) * φ m := by
      have hconv := hφ.2 hx (interior_subset hm)
        (by positivity) (by positivity) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simpa [y, smul_eq_mul, add_comm, add_left_comm, add_assoc] using hconv
    have hay_eq : a y = (1 / 2 : ℝ) * a x + (1 / 2 : ℝ) * a m := by
      have hy_line : y = AffineMap.lineMap x m (1 / 2 : ℝ) := by
        rw [AffineMap.lineMap_apply_module]
        dsimp [y]
        ring_nf
      rw [hy_line]
      calc
        a (AffineMap.lineMap x m (1 / 2 : ℝ)) = AffineMap.lineMap (a x) (a m) (1 / 2 : ℝ) := by
          exact a.apply_lineMap x m (1 / 2 : ℝ)
        _ = (1 - (1 / 2 : ℝ)) * a x + (1 / 2 : ℝ) * a m := by
          rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
        _ = (1 / 2 : ℝ) * a x + (1 / 2 : ℝ) * a m := by ring
    rw [ha_eq] at hay_eq
    linarith
  exact ⟨a, ha_lower, ha_eq⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A real-valued convex function on `G` in a finite-dimensional real normed space has an
ambient affine minorant on `G` touching it at each intrinsic interior point `m`. The
construction takes a minorant on the affine span and extends it to the ambient space. -/
theorem exists_affineMinorant_touch_of_mem_intrinsicInterior {G : Set F}
    {φ : F → ℝ} {m : F} (hm : m ∈ intrinsicInterior ℝ G) (hφ : ConvexOn ℝ G φ) :
    ∃ a : F →ᵃ[ℝ] ℝ, (∀ x ∈ G, a x ≤ φ x) ∧ a m = φ m := by
  let Carrier : Set (_root_.affineSpan ℝ G) := ((↑) ⁻¹' G : Set (_root_.affineSpan ℝ G))
  obtain ⟨mₛ, hmₛ, hm_coe⟩ :
      ∃ y : _root_.affineSpan ℝ G, y ∈ interior Carrier ∧ (y : F) = m := by
    simpa [Carrier] using hm
  -- Local instance justification (proof-local temporary data): the transported point mₛ supplies the affine span torsor nonemptiness needed by constVSub.
  letI : Nonempty (_root_.affineSpan ℝ G) := ⟨mₛ⟩
  let e := AffineIsometryEquiv.constVSub ℝ mₛ
  let γ : (_root_.affineSpan ℝ G).direction →ᵃ[ℝ] F :=
    (_root_.affineSpan ℝ G).subtype.comp e.symm.toAffineEquiv.toAffineMap
  let H : Set (_root_.affineSpan ℝ G).direction := γ ⁻¹' G
  have hH : H = e '' Carrier := by
    ext v
    constructor
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      simpa [H, Carrier, γ]
    · rintro ⟨x, hx, rfl⟩
      simpa [H, Carrier, γ]
  have hzero : (0 : (_root_.affineSpan ℝ G).direction) ∈ interior H := by
    rw [hH]
    have hm_img : e mₛ ∈ e '' interior Carrier := ⟨mₛ, hmₛ, rfl⟩
    have himage : e '' interior Carrier = interior (e '' Carrier) :=
      e.toHomeomorph.image_interior Carrier
    have hm_int : e mₛ ∈ interior (e '' Carrier) := by
      exact himage ▸ hm_img
    simpa [e] using hm_int
  have hψ : ConvexOn ℝ H (fun v : (_root_.affineSpan ℝ G).direction ↦ φ (γ v)) := by
    -- after translating the affine-span carrier to the direction space, convexity
    -- becomes an ordinary `ConvexOn` statement on the vector-space carrier `H`.
    exact hφ.comp_affineMap γ
  obtain ⟨b, hb_lower, hb_eq⟩ :=
    affine_minorant_touching_of_mem_interior_of_finiteDimensional hzero hψ
  let c : (_root_.affineSpan ℝ G) →ᵃ[ℝ] ℝ := b.comp e.toAffineEquiv.toAffineMap
  have hc_lower : ∀ x : _root_.affineSpan ℝ G, x ∈ Carrier → c x ≤ φ x := by
    intro x hx
    have hex : e x ∈ H := by
      simpa [H, Carrier, γ] using hx
    calc
      c x = b (e x) := by rfl
      _ ≤ φ (γ (e x)) := hb_lower (e x) hex
      _ = φ x := by simp [γ, e]
  have hc_eq : c mₛ = φ m := by
    -- the translated affine minorant touches at `0`, which pulls back to the
    -- original point `m`.
    calc
      c mₛ = b 0 := by simp [c, e]
      _ = φ (γ 0) := hb_eq
      _ = φ ↑mₛ := by simp [γ, e]
      _ = φ m := by simpa using congrArg φ hm_coe
  obtain ⟨a, ha_ext⟩ := AffineSubspace.exists_affineMap_extension (_root_.affineSpan ℝ G) c
  have ha_lower : ∀ x ∈ G, a x ≤ φ x := by
    intro x hx
    let xₛ : _root_.affineSpan ℝ G := ⟨x, subset_affineSpan ℝ G hx⟩
    have hxₛ : xₛ ∈ Carrier := by
      simpa [Carrier, xₛ]
    -- every ambient point of `G` is represented by a point of the affine span, so
    -- the affine lower bound descends through the extension map.
    calc
      a x = c xₛ := by simpa [xₛ] using ha_ext xₛ
      _ ≤ φ xₛ := hc_lower xₛ hxₛ
      _ = φ x := rfl
  have ha_eq : a m = φ m := by
    simpa [hm_coe] using (ha_ext mₛ).trans hc_eq
  exact ⟨a, ha_lower, ha_eq⟩

end ConvexOn

namespace ERealFunction

open scoped InnerProductSpace

variable {H : Type u} [Inner ℝ H]

/-- An extended-real-valued function `f` has a continuous affine minorant with prescribed
slope `u` if it dominates `x ↦ ⟪x, u⟫_ℝ + η` everywhere for some real offset `η`.
The predicate uses only the real pairing on the domain. -/
def HasContinuousAffineMinorantWithSlope (f : H → EReal) (u : H) : Prop :=
  ∃ η : ℝ, ∀ x : H, (((⟪x, u⟫_ℝ + η : ℝ) : EReal) ≤ f x)

/-- A continuous affine minorant of `f` with prescribed slope `u` exists exactly when
the shifted function `x ↦ f x - ⟪x, u⟫_ℝ` has a real lower bound. -/
theorem hasContinuousAffineMinorantWithSlope_iff
    (f : H → EReal) (u : H) :
    HasContinuousAffineMinorantWithSlope f u ↔
      ∃ η : ℝ, ∀ x : H, (η : EReal) ≤ f x - ((⟪x, u⟫_ℝ : ℝ) : EReal) := by
  constructor
  · rintro ⟨η, hη⟩
    refine ⟨η, fun x ↦ ?_⟩
    refine (EReal.le_sub_iff_add_le
      (.inl (EReal.coe_ne_bot ⟪x, u⟫_ℝ)) (.inl (EReal.coe_ne_top ⟪x, u⟫_ℝ))).2 ?_
    simpa [EReal.coe_add, add_comm] using hη x
  · rintro ⟨η, hη⟩
    refine ⟨η, fun x ↦ ?_⟩
    have hx : (η : EReal) + ((⟪x, u⟫_ℝ : ℝ) : EReal) ≤ f x :=
      (EReal.le_sub_iff_add_le
        (.inl (EReal.coe_ne_bot ⟪x, u⟫_ℝ)) (.inl (EReal.coe_ne_top ⟪x, u⟫_ℝ))).1 (hη x)
    simpa [EReal.coe_add, add_comm] using hx

end ERealFunction

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A proper lower semicontinuous convex extended-real-valued function on a real normed
space dominates a continuous linear functional plus a real constant. -/
lemma exists_affine_minorant_of_proper_closed_convex
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f) :
    ∃ l : E →L[ℝ] ℝ, ∃ c : ℝ, ∀ y, ((l y + c : ℝ) : EReal) ≤ f y := by
  -- Separate a point strictly below the epigraph from the closed convex real epigraph.
  rcases hf_proper.effective_domain_nonempty with ⟨x0, hx0_eff⟩
  have hx0_top : f x0 ≠ ⊤ := (mem_effective_domain.mp hx0_eff).ne
  have hx0_bot : f x0 ≠ ⊥ := hf_proper.ne_bot x0
  let a : ℝ := (f x0).toReal - 1
  have hx0_val : f x0 = (((f x0).toReal : ℝ) : EReal) := by
    exact (EReal.coe_toReal hx0_top hx0_bot).symm
  have hax : (a : EReal) < f x0 := by
    rw [hx0_val]
    dsimp [a]
    exact_mod_cast sub_lt_self ((f x0).toReal) zero_lt_one
  have hconv : Convex ℝ (realEpigraph f) := by
    simpa [realEpigraph, is_convex_function] using hf_convex
  have hclosed : IsClosed (realEpigraph f) :=
    (lowerSemicontinuous_iff_isClosed_real_epigraph f).1 hf_closed
  have hpoint_out : (x0, a) ∉ realEpigraph f := by
    simpa [realEpigraph, not_le] using hax
  obtain ⟨L, u, hLu, hLepi⟩ :=
    geometric_hahn_banach_point_closed hconv hclosed hpoint_out
  let l0 : E →L[ℝ] ℝ := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let k : ℝ := L (((0 : E), (1 : ℝ)))
  have hk_eval (y : E) (t : ℝ) : L (y, t) = l0 y + k * t := by
    have hk : (L.comp (ContinuousLinearMap.inr ℝ E ℝ)) t = k * t := by
      calc
        (L.comp (ContinuousLinearMap.inr ℝ E ℝ)) t = L (((0 : E), t)) := rfl
        _ = L (t • (((0 : E), (1 : ℝ)))) := by simp
        _ = t * L (((0 : E), (1 : ℝ))) := by
          rw [ContinuousLinearMap.map_smul]
          simp [smul_eq_mul]
        _ = k * t := by simp [k, mul_comm]
    calc
      L (y, t) = (L.comp (ContinuousLinearMap.inl ℝ E ℝ)) y +
          (L.comp (ContinuousLinearMap.inr ℝ E ℝ)) t := by
            simpa using (ContinuousLinearMap.comp_inl_add_comp_inr L (y, t)).symm
      _ = l0 y + k * t := by rw [hk]
  have hx0_mem : (x0, (f x0).toReal) ∈ realEpigraph f := by
    rw [realEpigraph]
    change f x0 ≤ (((f x0).toReal : ℝ) : EReal)
    rw [EReal.coe_toReal hx0_top hx0_bot]
  have hk_pos : 0 < k := by
    -- Evaluating the separator at the two points above `x0` forces a positive vertical coefficient.
    have hsep : L (x0, a) < L (x0, (f x0).toReal) := hLu.trans (hLepi _ hx0_mem)
    rw [hk_eval, hk_eval] at hsep
    dsimp [a] at hsep
    linarith
  let l : E →L[ℝ] ℝ := -((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) • l0
  let c : ℝ := (((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 x0 + a)
  refine ⟨l, c, ?_⟩
  intro y
  by_cases hy_top : f y = ⊤
  · simp [hy_top]
  · have hy_bot : f y ≠ ⊥ := hf_proper.ne_bot y
    have hy_mem : (y, (f y).toReal) ∈ realEpigraph f := by
      rw [realEpigraph]
      change f y ≤ (((f y).toReal : ℝ) : EReal)
      rw [EReal.coe_toReal hy_top hy_bot]
    have hsep : L (x0, a) < L (y, (f y).toReal) := hLu.trans (hLepi _ hy_mem)
    rw [hk_eval, hk_eval] at hsep
    have hreal : -(((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 y) +
        ((((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 x0) + a) ≤ (f y).toReal := by
      have hmul := mul_le_mul_of_nonneg_left hsep.le (inv_nonneg.mpr hk_pos.le)
      have hk_ne : k ≠ 0 := by linarith
      dsimp only
      field_simp [hk_ne] at hmul ⊢
      linarith
    have hcoe : (((-(((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 y) +
        ((((⟨k, hk_pos⟩ : PosReal)⁻¹ : ℝ) * l0 x0) + a) : ℝ)) : EReal) ≤
        (((f y).toReal : ℝ) : EReal) :=
      EReal.coe_le_coe hreal
    have hy_val : f y = (((f y).toReal : ℝ) : EReal) := by
      exact (EReal.coe_toReal hy_top hy_bot).symm
    rw [hy_val]
    simpa [l, c, EReal.coe_add] using hcoe

end

namespace ERealFunction

open scoped InnerProductSpace

/-- Every function in `Γ₀(H)` on a complete real inner product space admits a continuous
affine minorant that touches it at a point `p` of its effective domain. The minorant has
the form `y ↦ ⟪y - p, u⟫_ℝ + (f p).toReal` and bounds `f` from below on all of `H`. -/
theorem exists_touching_affine_minorant_of_mem_gammaZero
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) :
    ∃ p ∈ effectiveDomain f, ∃ u : H, ∀ y : H,
      ((⟪y - p, u⟫_ℝ + (f p : EReal).toReal : ℝ) : EReal) ≤ (f y : EReal) := by
  obtain ⟨x, hx⟩ := hf.2.nonempty
  let ξ : ℝ := (f x : EReal).toReal - 1
  have hξ : ξ < (f x : EReal).toReal := sub_lt_self _ zero_lt_one
  let z : H × ℝ :=
    @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
      (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (x, ξ)
  let p : H := z.1
  let π : ℝ := z.2
  have hproj : (p, π) = z := rfl
  have hz : (p, π) ∈ realEpigraph f.asEReal := by
    rw [hproj]
    exact @projectionPoint_mem (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
      (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (x, ξ)
  have hp : p ∈ effectiveDomain f := mem_effective_domain_of_mem_realEpigraph hz
  refine ⟨p, hp, (π - ξ)⁻¹ • (x - p), ?_⟩
  intro y
  by_cases hy : y ∈ effectiveDomain f
  · exact affine_minorant_on_domain_of_epigraphProjection hf hx hξ hproj y hy
  · have htop : (f y : EReal) = ⊤ := (not_mem_effective_domain_iff (f := f.asEReal)).mp hy
    rw [htop]
    exact le_top

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The real-height epigraph of a function in `Γ₀(H)` has nonempty interior if its
effective domain contains an interior point. -/
private theorem realEpigraph_interior_nonempty
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x : H}
    (hx : x ∈ interior (effectiveDomain f)) : (interior (realEpigraph f.asEReal)).Nonempty := by
  obtain ⟨x₀, r, hr, hsup⟩ := exists_ball_sSup_lt_top_of_lowerSemicontinuous f hf.1 hx
  obtain ⟨a, ha⟩ : ∃ a : ℝ,
      sSup ((fun y : H ↦ (f y : EReal)) '' Metric.ball x₀ r) ≤ (a : EReal) :=
    ⟨_, EReal.le_coe_toReal hsup.ne⟩
  let U : Set (H × ℝ) := Metric.ball x₀ r ×ˢ Ioi a
  have hU : IsOpen U := Metric.isOpen_ball.prod isOpen_Ioi
  have hsub : U ⊆ realEpigraph f.asEReal := by
    rintro ⟨y, η⟩ ⟨hy, hη⟩
    rw [mem_realEpigraph]
    exact (le_sSup (mem_image_of_mem (fun y : H ↦ (f y : EReal)) hy)).trans
      (ha.trans (EReal.coe_le_coe (le_of_lt hη)))
  exact ⟨(x₀, a + 1), interior_maximal hsub hU
    ⟨Metric.mem_ball_self hr, lt_add_of_pos_right a zero_lt_one⟩⟩

/-- The graph point above an interior effective-domain point of a `Γ₀(H)` function is
the ℓ² projection of a point below the graph whose base is also interior. -/
private theorem exists_exterior_epigraphProjection
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x : H}
    (hx : x ∈ interior (effectiveDomain f)) :
    ∃ z : H, ∃ ζ : ℝ,
      z ∈ interior (effectiveDomain f) ∧
      ζ < (f z : EReal).toReal ∧
      (z, ζ) ∉ realEpigraph f.asEReal ∧
      (x, (f x : EReal).toReal) =
        @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
          (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (z, ζ) := by
  let C := realEpigraph f.asEReal
  let p : H × ℝ := (x, (f x : EReal).toReal)
  have hheight {w : H × ℝ} :
      w ∈ C ↔ w.1 ∈ effectiveDomain f ∧ (f w.1 : EReal).toReal ≤ w.2 := by
    change w ∈ {q : H × ℝ | f.asEReal q.1 ≤ (q.2 : EReal)} ↔ _
    rw [realEpigraph_eq_toRealEpigraphOnEffectiveDomain (fun y _ ↦ ne_of_gt (f y).2)]
    rfl
  have hpC : p ∈ C := hheight.mpr ⟨interior_subset hx, le_rfl⟩
  have hpfrontier : p ∈ frontier C := by
    rw [mem_frontier_iff_notMem_interior hpC]
    intro hpint
    let γ : ℝ → H × ℝ := fun η ↦ (x, η)
    have hopen : IsOpen (γ ⁻¹' interior C) :=
      isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    have hmem : p.2 ∈ γ ⁻¹' interior C := hpint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
    have hbelow : p.2 - ε / 2 ∈ Metric.ball p.2 ε := by
      rw [Metric.mem_ball, Real.dist_eq, show p.2 - ε / 2 - p.2 = -(ε / 2) by ring,
        abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hbelowC : (x, p.2 - ε / 2) ∈ C := interior_subset (hball hbelow)
    have hle : p.2 ≤ p.2 - ε / 2 := (hheight.mp hbelowC).2
    linarith
  have hclosed : IsClosed C :=
    (lowerSemicontinuous_iff_isClosed_real_epigraph f.asEReal).mp hf.1
  have hconvex : Convex ℝ C := convex_epigraph_asEReal_of_mem_gammaZero hf
  have hnonempty : C.Nonempty := ⟨p, hpC⟩
  have hsupport : p ∈ @Set.supportPoints (H × ℝ) (L2Prod.normedAddCommGroupToProd H ℝ)
      (L2Prod.innerProductSpaceToProd H ℝ) C := by
    rw [@Set.supportPoints_eq_frontier_of_closed_convex_nonempty_interior (H × ℝ)
      (L2Prod.normedAddCommGroupToProd H ℝ) (L2Prod.innerProductSpaceToProd H ℝ)
      (L2Prod.completeSpaceToProd H ℝ) C hclosed hconvex (realEpigraph_interior_nonempty hf hx)]
    exact hpfrontier
  rw [@Set.supportPoints_eq_projectionPoint_image_compl (H × ℝ)
    (L2Prod.normedAddCommGroupToProd H ℝ) (L2Prod.innerProductSpaceToProd H ℝ)
    (L2Prod.completeSpaceToProd H ℝ) C hnonempty hclosed hconvex] at hsupport
  obtain ⟨w₀, hw₀out, hw₀proj⟩ := hsupport
  let γ : ℝ → H := fun t ↦ x + t • (w₀.1 - x)
  have hγopen : IsOpen (γ ⁻¹' interior (effectiveDomain f)) :=
    isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have hγzero : (0 : ℝ) ∈ γ ⁻¹' interior (effectiveDomain f) := by
    change x + (0 : ℝ) • (w₀.1 - x) ∈ interior (effectiveDomain f)
    simpa using hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hγopen.mem_nhds hγzero)
  let t := ε / 2
  have ht : 0 < t := half_pos hε
  let w : H × ℝ := p + t • (w₀ - p)
  have hwint : w.1 ∈ interior (effectiveDomain f) := by
    change γ t ∈ interior (effectiveDomain f)
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
    exact half_lt_self hε
  let hcheb := isChebyshev_epigraph_of_mem_gammaZero hf
  let proj : H × ℝ → H × ℝ :=
    @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ) C hcheb
  have hproj₀ : proj w₀ = p := hw₀proj
  have hwproj : proj w = p := by
    have hray : proj (proj w₀ + t • (w₀ - proj w₀)) = proj w₀ :=
      @projectionPoint_ray_fixed_of_nonempty_isClosed_convex (H × ℝ)
        (L2Prod.normedAddCommGroupToProd H ℝ) (L2Prod.innerProductSpaceToProd H ℝ)
        (L2Prod.completeSpaceToProd H ℝ) C hnonempty hclosed hconvex w₀ t ht.le
    rwa [hproj₀] at hray
  have hwout : w ∉ C := by
    intro hwC
    have hself : proj w = w :=
      @IsChebyshev.projectionPoint_eq_self_of_mem (H × ℝ)
        (WithLp.pseudoMetricSpaceToProd 2 H ℝ) C hcheb w hwC
    have hzero : t • (w₀ - p) = 0 :=
      add_left_cancel (show p + t • (w₀ - p) = p + 0 by
        rw [add_zero]
        exact hself.symm.trans hwproj)
    have heq : w₀ = p := sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left ht.ne')
    exact hw₀out (heq.symm ▸ hpC)
  have hwbelow : w.2 < (f w.1 : EReal).toReal :=
    lt_of_not_ge fun hle ↦ hwout (hheight.mpr ⟨interior_subset hwint, hle⟩)
  exact ⟨w.1, w.2, hwint, hwbelow, hwout, hwproj.symm⟩

/-- A projection from below the graph onto a graph point of a `Γ₀(H)` function gives
a continuous affine minorant that touches the function at that graph point. -/
private theorem supporting_affine_minorant_of_projection_contact
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x z : H} {ζ : ℝ}
    (hz : z ∈ effectiveDomain f) (hζ : ζ < (f z : EReal).toReal)
    (hproj :
      (x, (f x : EReal).toReal) =
        @projectionPoint (H × ℝ) (WithLp.pseudoMetricSpaceToProd 2 H ℝ)
          (realEpigraph f.asEReal) (isChebyshev_epigraph_of_mem_gammaZero hf) (z, ζ)) :
    ∃ g : H →ᴬ[ℝ] ℝ,
      g x = (f x : EReal).toReal ∧ ∀ y : H, (g y : EReal) ≤ (f y : EReal) := by
  let p := (f x : EReal).toReal
  let u : H := (p - ζ)⁻¹ • (z - x)
  let L := InnerProductSpace.toDual ℝ H u
  let g := L.toContinuousAffineMap + ContinuousAffineMap.const ℝ H (p - L x)
  have hg (y : H) : g y = ⟪y - x, u⟫_ℝ + p := by
    change L y + (p - L x) = _
    dsimp only [L]
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_comm y u, real_inner_comm x u, inner_sub_left]
    ring
  refine ⟨g, by simp [hg, p], fun y ↦ ?_⟩
  by_cases hy : y ∈ effectiveDomain f
  · rw [hg]
    exact affine_minorant_on_domain_of_epigraphProjection hf hz hζ hproj y hy
  · have htop : (f y : EReal) = ⊤ := (not_mem_effective_domain_iff (f := f.asEReal)).mp hy
    rw [htop]
    exact le_top

/-- At each point `x` in the interior of the effective domain of a `Γ₀(H)` function on a
complete real inner product space, a continuous affine minorant touches the function
at `x` and bounds it from below on the whole space. In coordinates the minorant has
the form `y ↦ ⟪y - x, u⟫_ℝ + (f x).toReal` for some `u : H`. -/
theorem exists_supporting_affine_minorant
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {x : H}
    (hx : x ∈ interior (effectiveDomain f)) :
    ∃ g : H →ᴬ[ℝ] ℝ,
      g x = (f x : EReal).toReal ∧ ∀ y : H, (g y : EReal) ≤ (f y : EReal) := by
  obtain ⟨z, ζ, hz, hζ, _, hproj⟩ := exists_exterior_epigraphProjection hf hx
  exact supporting_affine_minorant_of_projection_contact hf (interior_subset hz) hζ hproj

end

/-- A proper lower semicontinuous convex extended-real-valued function on a real normed
space has a finite real lower bound on every bounded set. The operator norm of a
continuous affine minorant's linear part bounds its variation from the origin. -/
theorem exists_real_lower_bound_on_bounded
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f) (hf_convex : is_convex_function f)
    {C : Set E} (hC_bounded : Bornology.IsBounded C) :
    ∃ m : ℝ, ∀ x ∈ C, (m : EReal) ≤ f x := by
  obtain ⟨l, c, hminor⟩ := exists_affine_minorant_of_proper_closed_convex
    f hf_proper hf_closed hf_convex
  obtain ⟨R, hR⟩ := hC_bounded.subset_closedBall (0 : E)
  refine ⟨c - ‖l‖ * R, fun x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hl_abs : |l x| ≤ ‖l‖ * R := by
    simpa only [Real.norm_eq_abs] using l.le_opNorm_of_le hx_norm
  have hl_lower : -(‖l‖ * R) ≤ l x := (abs_le.mp hl_abs).1
  have hreal : c - ‖l‖ * R ≤ l x + c := by linarith
  exact (EReal.coe_le_coe hreal).trans (hminor x)

/-- The values of a `Γ₀(H)` function on any bounded subset of a real Hilbert space
are bounded below by a finite real number, as follows from a continuous affine minorant. -/
theorem bddBelow_on_bounded_of_mem_gammaZero
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → Set.Ioi (⊥ : EReal)} (hf : f ∈ Γ₀(H)) {C : Set H}
    (hC_bounded : Bornology.IsBounded C) :
    BddBelow (Set.range fun x : C ↦ (f x : EReal)) := by
  obtain ⟨m, hm⟩ := exists_real_lower_bound_on_bounded
    (fun x : H ↦ (f x : EReal)) (isProper_of_mem_gammaZero hf) (mem_gammaZero_iff.mp hf).1
    (convex_epigraph_asEReal_of_mem_gammaZero hf) hC_bounded
  refine ⟨(m : EReal), ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hm x x.property

end ERealFunction
