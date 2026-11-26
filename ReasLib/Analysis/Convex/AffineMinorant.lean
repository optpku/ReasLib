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

@[expose] public section

open Function Set

universe u

/-- The family of affine minorants of `φ` on `s`, given by restrictions of ambient
linear maps plus constants. -/
def affineMinorantsOn {E : Type u} [AddCommGroup E] [Module ℝ E]
    (s : Set E) (φ : E → ℝ) : Set (s → ℝ) :=
  {g | g ≤ s.restrict φ ∧ ∃ l : E →ₗ[ℝ] ℝ, ∃ c : ℝ, g = s.restrict l + const s c}

/-- A function on `s` belongs to `affineMinorantsOn s φ` exactly when it lies below
`φ` on `s` and is the restriction of a linear map plus a constant. -/
lemma mem_affineMinorantsOn {E : Type u} [AddCommGroup E] [Module ℝ E]
    {s : Set E} {φ : E → ℝ} {g : s → ℝ} :
    g ∈ affineMinorantsOn s φ ↔
      g ≤ s.restrict φ ∧ ∃ l : E →ₗ[ℝ] ℝ, ∃ c : ℝ, g = s.restrict l + const s c := by
  rfl

/-- If every point of `s` has a touching affine minorant, the family of affine
minorants is nonempty and its pointwise supremum is the restriction of `φ` to `s`. -/
lemma affineMinorantsOn_nonempty_and_sSup_eq_of_forall_contact {E : Type u}
    [AddCommGroup E] [Module ℝ E] {s : Set E} {φ : E → ℝ}
    (hcontact : ∀ x₀ : s, ∃ g ∈ affineMinorantsOn s φ, g x₀ = φ x₀) :
    (affineMinorantsOn s φ).Nonempty ∧
      sSup (affineMinorantsOn s φ) = s.restrict φ := by
  have hne : (affineMinorantsOn s φ).Nonempty := by
    by_cases hs : Nonempty s
    · rcases hs with ⟨x⟩
      rcases hcontact x with ⟨g, hg, -⟩
      exact ⟨g, hg⟩
    · have hs_empty : IsEmpty s := not_nonempty_iff.mp hs
      refine ⟨s.restrict (0 : E →ₗ[ℝ] ℝ) + const s 0, ?_⟩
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
    simpa [hx] using
      le_csSup ((monotone_eval x).map_bddAbove
        ⟨s.restrict φ, fun f hf y ↦ (mem_affineMinorantsOn.mp hf).1 y⟩)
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
    (hIsLUB : IsLUB (affineMinorantsOn s φ) (s.restrict φ)) :
    ∃ g : ℕ → s → ℝ, (∀ n : ℕ, g n ∈ affineMinorantsOn s φ) ∧
      ⨆ n, g n = s.restrict φ := by
  obtain ⟨F', hF'sub, hF'count, hF'lub⟩ :=
    exists_countable_lowerSemicontinuous_isLUB
      (fun f hf ↦ lowerSemicontinuous_of_mem_affineMinorantsOn hf) hIsLUB
  rcases hne with ⟨g₀, hg₀⟩
  let F'' : Set (s → ℝ) := insert g₀ F'
  have hF''count : F''.Countable := hF'count.insert g₀
  have hF''lub : IsLUB F'' (s.restrict φ) := by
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
  · have hsSup_eq : sSup F'' = s.restrict φ := hF''lub.csSup_eq hF''nonempty
    rw [hg_range, sSup_range] at hsSup_eq
    exact hsSup_eq

/-- A supporting slope inequality on `I` yields an affine minorant touching `φ` at `x₀`. -/
lemma exists_affineMinorant_touch_of_supportingSlope {I : Set ℝ} {φ : ℝ → ℝ}
    (x₀ : I) (t : ℝ)
    (hslope : ∀ y ∈ I, φ x₀ + t * (y - x₀) ≤ φ y) :
    ∃ g ∈ affineMinorantsOn I φ, g x₀ = φ x₀ := by
  let l : ℝ →ₗ[ℝ] ℝ := t • 1
  let g : I → ℝ := Set.restrict I l + const I (φ x₀ - t * x₀)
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
  have hx_le : l x + c ≤ φ x := by simpa using hminor ⟨x, hx⟩
  have hy_le : l y + c ≤ φ y := by simpa using hminor ⟨y, hy⟩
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
    φ (a * x + b * y) = l (a * x + b * y) + c := by simpa [z] using hz.symm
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
      simpa [a, Pi.add_apply, Set.restrict] using h
    · intro x
      simp [a, Pi.add_apply, Set.restrict]
  · rintro ⟨a, ha_lower, ha_eq⟩
    refine mem_affineMinorantsOn.mpr ⟨fun x ↦ ha_eq x ▸ ha_lower x x.2, a.linear, a 0, ?_⟩
    ext x
    rw [← ha_eq x]
    have hdecomp := congrArg (fun f : F → ℝ ↦ f x) a.decomp
    simpa [Pi.add_apply, Set.restrict] using hdecomp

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
