/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.ExposedFace
public import ReasLib.Optimization.Constraints.ExposedFace.Facet
public import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import ReasLib.Analysis.Convex.Edge
import ReasLib.Analysis.Convex.MatrixPolyhedron.FaceDimension
import ReasLib.Analysis.Convex.MatrixPolyhedron.FacetCharacterization
import ReasLib.Analysis.Convex.RecessionCone.AffineSubspace
import ReasLib.LinearAlgebra.AffineSubspace.Direction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counting exposed faces of polyhedra

A nonempty codimension-two exposed face lies in at most two facets, and a
nonempty polyhedron has at most two facets if its dimension modulo lineality is
at most one. The module bounds the number of zero-dimensional exposed faces by
twice the number of one-dimensional exposed faces plus two. In ambient dimension
`d ≥ 3`, the number of exposed faces of dimension at least `d - 1` is bounded by
twice the number of exposed faces of dimension `d - 2` plus three.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 5.6.
-/

public section

namespace MatrixPolyhedron

open scoped BigOperators Matrix

/-- In a space of dimension at most two, three linear functionals
cannot each have a point where it alone vanishes while the other two are strictly negative. -/
private lemma three_functionals_not_pairwise_exclusive
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V ≤ 2)
    (a b c : Module.Dual ℝ V)
    (u v w : V)
    (hau : a u = 0) (hbu : b u < 0) (hcu : c u < 0)
    (hav : a v < 0) (hbv : b v = 0) (hcv : c v < 0)
    (haw : a w < 0) (hbw : b w < 0) (hcw : c w = 0) : False := by
  have ha_ne : a ≠ 0 := by
    intro ha
    have := congrArg (fun f : Module.Dual ℝ V ↦ f v) ha
    simp [hav.ne] at this
  have hab : LinearIndependent ℝ ![a, b] := by
    rw [LinearIndependent.pair_iff' ha_ne]
    intro t htab
    have heval := congrArg (fun f : Module.Dual ℝ V ↦ f u) htab
    simp [hau] at heval
    linarith
  have hdim_ge : 2 ≤ Module.finrank ℝ V := by
    have hspan := Submodule.finrank_mono
      (show Submodule.span ℝ (Set.range ![a, b]) ≤
        (⊤ : Submodule ℝ (Module.Dual ℝ V)) from le_top)
    rw [finrank_span_eq_card hab] at hspan
    simpa using hspan
  have hdim_eq : Module.finrank ℝ V = 2 := by omega
  have hspan_top : Submodule.span ℝ (Set.range ![a, b]) = ⊤ :=
    hab.span_eq_top_of_card_eq_finrank (by simp [hdim_eq])
  have hc_span : c ∈ Submodule.span ℝ ({a, b} : Set (Module.Dual ℝ V)) := by
    have hc_top : c ∈ (⊤ : Submodule ℝ (Module.Dual ℝ V)) := trivial
    rw [← hspan_top] at hc_top
    have hc_ba : c ∈ Submodule.span ℝ ({b, a} : Set (Module.Dual ℝ V)) := by
      simpa using hc_top
    have hp : ({b, a} : Set (Module.Dual ℝ V)) = {a, b} := by
      ext f
      simp [or_comm]
    rwa [hp] at hc_ba
  rcases Submodule.mem_span_pair.mp hc_span with ⟨α, β, habc⟩
  have hu_eval := congrArg (fun f : Module.Dual ℝ V ↦ f u) habc
  have hv_eval := congrArg (fun f : Module.Dual ℝ V ↦ f v) habc
  have hw_eval := congrArg (fun f : Module.Dual ℝ V ↦ f w) habc
  have hβ_pos : 0 < β := by
    by_contra hβ
    have hβ_nonpos : β ≤ 0 := le_of_not_gt hβ
    have hmul : 0 ≤ β * b u := mul_nonneg_of_nonpos_of_nonpos hβ_nonpos hbu.le
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hau, mul_zero,
      zero_add] at hu_eval
    linarith
  have hα_pos : 0 < α := by
    by_contra hα
    have hα_nonpos : α ≤ 0 := le_of_not_gt hα
    have hmul : 0 ≤ α * a v := mul_nonneg_of_nonpos_of_nonpos hα_nonpos hav.le
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hbv, mul_zero,
      add_zero] at hv_eval
    linarith
  have hαw : α * a w < 0 := mul_neg_of_pos_of_neg hα_pos haw
  have hβw : β * b w < 0 := mul_neg_of_pos_of_neg hβ_pos hbw
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hw_eval
  linarith

/-- A dual of a vector space of dimension at most one again has
dimension at most one. -/
private lemma dual_finrank_le_one_of_finrank_le_one
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V ≤ 1) :
    Module.finrank ℝ (Module.Dual ℝ V) ≤ 1 := by
  -- The dual and the original space have the same finite dimension.
  calc
    Module.finrank ℝ (Module.Dual ℝ V) = Module.finrank ℝ V :=
      Subspace.dual_finrank_eq
    _ ≤ 1 := hdim

/-- On a vector space of dimension at most one, three affine
inequalities cannot each have a point where exactly that inequality is tight. -/
private lemma three_affine_functionals_not_pairwise_exclusive
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V ≤ 1)
    (a b c : Module.Dual ℝ V) (ra rb rc : ℝ)
    (u v w : V) (huv : u ≠ v)
    (hau : a u = ra) (hbu : b u < rb) (hcu : c u < rc)
    (hav : a v < ra) (hbv : b v = rb) (hcv : c v < rc)
    (haw : a w < ra) (hbw : b w < rb) (hcw : c w = rc) : False := by
  let uv : V := v - u
  have huv_ne : uv ≠ 0 := by simpa [uv, sub_ne_zero] using huv.symm
  have hdim_pos : 0 < Module.finrank ℝ V :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨uv, huv_ne⟩
  have hdim_eq : Module.finrank ℝ V = 1 := by omega
  obtain ⟨t, ht⟩ :=
    ((finrank_eq_one_iff_of_nonzero' uv huv_ne).mp hdim_eq) (w - u)
  have hw_line : w = AffineMap.lineMap u v t := by
    rw [AffineMap.lineMap_apply_module']
    have ht' : t • (v - u) = w - u := by simpa [uv] using ht
    rw [ht']
    abel
  have ha_eval := congrArg a hw_line
  have hb_eval := congrArg b hw_line
  have hc_eval := congrArg c hw_line
  simp only [AffineMap.lineMap_apply_module, map_add, map_smul,
    smul_eq_mul] at ha_eval hb_eval hc_eval
  have ht_pos : 0 < t := by
    by_contra ht
    have ht_nonpos : t ≤ 0 := le_of_not_gt ht
    nlinarith
  have ht_lt_one : t < 1 := by
    by_contra ht
    have ht_ge : 1 ≤ t := le_of_not_gt ht
    nlinarith
  nlinarith

/-- An affine set of direction dimension at most one cannot contain
three distinct extreme points.  A nonzero difference spans the direction, so the third point is
either inside the first segment or beyond one of its endpoints. -/
private lemma three_extremePoints_impossible_of_finrank_affineSpan_le_one
    {d : ℕ} {Q : Set (Fin d → ℝ)} {x y z : Fin d → ℝ}
    (hdim : Module.finrank ℝ (affineSpan ℝ Q).direction ≤ 1)
    (hx : x ∈ Q.extremePoints ℝ)
    (hy : y ∈ Q.extremePoints ℝ)
    (hz : z ∈ Q.extremePoints ℝ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  let D : Submodule ℝ (Fin d → ℝ) := (affineSpan ℝ Q).direction
  let vxy : D := ⟨y - x, by
    simpa [D, vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ Q hy.1) (subset_affineSpan ℝ Q hx.1)⟩
  let vxz : D := ⟨z - x, by
    simpa [D, vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ Q hz.1) (subset_affineSpan ℝ Q hx.1)⟩
  have hvxy_ne : vxy ≠ 0 := by
    intro hv
    have hv' := congrArg (fun v : D ↦ (v : Fin d → ℝ)) hv
    have hv'' : y - x = 0 := by simpa [vxy] using hv'
    exact hxy (sub_eq_zero.mp hv'').symm
  have hdim_pos : 0 < Module.finrank ℝ D :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨vxy, hvxy_ne⟩
  have hdim_eq : Module.finrank ℝ D = 1 := by
    dsimp [D] at hdim_pos ⊢
    omega
  obtain ⟨a, ha⟩ :=
    ((finrank_eq_one_iff_of_nonzero' vxy hvxy_ne).mp hdim_eq) vxz
  have ha_ambient : a • (y - x) = z - x := by
    simpa [vxy, vxz] using congrArg (fun v : D ↦ (v : Fin d → ℝ)) ha
  have hz_line : z = AffineMap.lineMap x y a := by
    rw [AffineMap.lineMap_apply_module']
    rw [ha_ambient]
    abel
  by_cases ha_open : a ∈ Set.Ioo (0 : ℝ) 1
  · have hz_open : z ∈ openSegment ℝ x y := by
      rw [openSegment_eq_image_lineMap]
      exact ⟨a, ha_open, hz_line.symm⟩
    have hx_eq_z := (mem_extremePoints_iff_left.mp hz).2 x hx.1 y hy.1 hz_open
    exact hxz hx_eq_z
  · have ha_zero : a ≠ 0 := by
      intro ha0
      apply hxz
      simpa [ha0] using hz_line.symm
    have ha_one : a ≠ 1 := by
      intro ha1
      apply hyz
      simpa [ha1] using hz_line.symm
    have ha_outside : a < 0 ∨ 1 < a := by
      rcases lt_trichotomy a 0 with haNeg | haZero | haPos
      · exact Or.inl haNeg
      · exact False.elim (ha_zero haZero)
      · rcases lt_trichotomy a 1 with haLt | haEq | haGt
        · exact False.elim (ha_open ⟨haPos, haLt⟩)
        · exact False.elim (ha_one haEq)
        · exact Or.inr haGt
    exact Set.extremePoints_forbid_lineMap_outside
      hx hy hxy hz.1 hz_line ha_outside

/-- A one-dimensional exposed face has at most two nonempty
zero-dimensional exposed subfaces.  Such a subface is a singleton extreme point of the containing
face, and three distinct endpoints are impossible on an affine line. -/
private lemma oneDimensionalExposedFace_zeroSubfaces_encard_le_two
    {d : ℕ} {Q G : Set (Fin d → ℝ)}
    (hQ : is_polyhedron Q)
    (hG_exposed : IsExposed ℝ Q G)
    (hG_dim : polyhedronDim G = 1) :
    {F : Set (Fin d → ℝ) |
      IsExposed ℝ Q F ∧ F.Nonempty ∧ F ⊆ G ∧ polyhedronDim F = 0}.encard ≤
        (2 : ℕ∞) := by
  classical
  let endpoints : Set (Set (Fin d → ℝ)) :=
    {F | IsExposed ℝ Q F ∧ F.Nonempty ∧ F ⊆ G ∧ polyhedronDim F = 0}
  have hendpoints_finite : endpoints.Finite :=
    (polyhedron_finite_faces hQ).subset (fun _ hF ↦ hF.1)
  change endpoints.encard ≤ (2 : ℕ∞)
  refine (Set.encard_le_coe_iff_finite_ncard_le (s := endpoints) (k := 2)).2
    ⟨hendpoints_finite, ?_⟩
  by_contra hle
  have hthree : 2 < endpoints.ncard := lt_of_not_ge hle
  obtain ⟨F₁, hF₁, F₂, hF₂, F₃, hF₃, hF₁F₂, hF₁F₃, hF₂F₃⟩ :=
    (Set.two_lt_ncard (s := endpoints) hendpoints_finite).mp hthree
  obtain ⟨x₁, hx₁F₁⟩ := hF₁.2.1
  obtain ⟨x₂, hx₂F₂⟩ := hF₂.2.1
  obtain ⟨x₃, hx₃F₃⟩ := hF₃.2.1
  obtain ⟨y₁, hF₁_singleton⟩ :=
    exists_eq_singleton_of_nonempty_finrank_direction_affineSpan_eq_zero
      hF₁.2.1 (by simpa [polyhedronDim] using hF₁.2.2.2)
  obtain ⟨y₂, hF₂_singleton⟩ :=
    exists_eq_singleton_of_nonempty_finrank_direction_affineSpan_eq_zero
      hF₂.2.1 (by simpa [polyhedronDim] using hF₂.2.2.2)
  obtain ⟨y₃, hF₃_singleton⟩ :=
    exists_eq_singleton_of_nonempty_finrank_direction_affineSpan_eq_zero
      hF₃.2.1 (by simpa [polyhedronDim] using hF₃.2.2.2)
  have hx₁y₁ : x₁ = y₁ := by simpa [hF₁_singleton] using hx₁F₁
  have hx₂y₂ : x₂ = y₂ := by simpa [hF₂_singleton] using hx₂F₂
  have hx₃y₃ : x₃ = y₃ := by simpa [hF₃_singleton] using hx₃F₃
  subst y₁
  subst y₂
  subst y₃
  have hlocal₁ : IsExposed ℝ G F₁ :=
    (isExposed_iff_isExposed_of_subset hQ hG_exposed).2 ⟨hF₁.1, hF₁.2.2.1⟩
  have hlocal₂ : IsExposed ℝ G F₂ :=
    (isExposed_iff_isExposed_of_subset hQ hG_exposed).2 ⟨hF₂.1, hF₂.2.2.1⟩
  have hlocal₃ : IsExposed ℝ G F₃ :=
    (isExposed_iff_isExposed_of_subset hQ hG_exposed).2 ⟨hF₃.1, hF₃.2.2.1⟩
  have hx₁extreme : x₁ ∈ G.extremePoints ℝ := by
    rw [hF₁_singleton] at hlocal₁
    exact hlocal₁.isExtreme.mem_extremePoints
  have hx₂extreme : x₂ ∈ G.extremePoints ℝ := by
    rw [hF₂_singleton] at hlocal₂
    exact hlocal₂.isExtreme.mem_extremePoints
  have hx₃extreme : x₃ ∈ G.extremePoints ℝ := by
    rw [hF₃_singleton] at hlocal₃
    exact hlocal₃.isExtreme.mem_extremePoints
  have hx₁x₂ : x₁ ≠ x₂ := by
    intro h
    apply hF₁F₂
    simp [hF₁_singleton, hF₂_singleton, h]
  have hx₁x₃ : x₁ ≠ x₃ := by
    intro h
    apply hF₁F₃
    simp [hF₁_singleton, hF₃_singleton, h]
  have hx₂x₃ : x₂ ≠ x₃ := by
    intro h
    apply hF₂F₃
    simp [hF₂_singleton, hF₃_singleton, h]
  exact three_extremePoints_impossible_of_finrank_affineSpan_le_one
    (by simpa [polyhedronDim] using hG_dim.le) hx₁extreme hx₂extreme hx₃extreme
      hx₁x₂ hx₁x₃ hx₂x₃

/-- Every nonempty exposed face of a polyhedron is itself a polyhedron.
This is the presentation bridge used when a face becomes the ambient set in a local incidence
argument. -/
private lemma isPolyhedron_of_nonempty_isExposed
    {d : ℕ} {Q G : Set (Fin d → ℝ)}
    (hQ : is_polyhedron Q) (hG_nonempty : G.Nonempty) (hG : IsExposed ℝ Q G) :
    is_polyhedron G := by
  rcases hQ with ⟨m, A, b, rfl⟩
  obtain ⟨I, hI⟩ :=
    exists_eq_active_constraint_face_of_isExposed A b G hG hG_nonempty
  rw [hI, active_constraint_face_eq_polyhedronAux]
  exact ⟨m + m, activeConstraintFaceMatrix A I, activeConstraintFaceRhs b I, rfl⟩

/-- Every nonempty zero-dimensional face of a positive-dimensional
polyhedron lies in a one-dimensional exposed face.  Choose a minimal strict exposed superface;
minimality makes the original face a facet of it, hence forces a one-step rank increase. -/
private lemma exists_oneDimensional_exposed_superface
    {d : ℕ} {Q F : Set (Fin d → ℝ)}
    (hQ : is_polyhedron Q)
    (hF_nonempty : F.Nonempty)
    (hF_exposed : IsExposed ℝ Q F)
    (hF_dim : polyhedronDim F = 0)
    (hQ_dim : 1 ≤ polyhedronDim Q) :
    ∃ G : Set (Fin d → ℝ),
      IsExposed ℝ Q G ∧ F ⊆ G ∧ polyhedronDim G = 1 := by
  classical
  let candidates : Set (Set (Fin d → ℝ)) :=
    {G | IsExposed ℝ Q G ∧ F ⊂ G}
  have hF_ne_Q : F ≠ Q := by
    intro h
    rw [h] at hF_dim
    omega
  have hQ_candidate : Q ∈ candidates :=
    ⟨IsExposed.refl Q, hF_exposed.subset.ssubset_of_ne hF_ne_Q⟩
  have hcandidates_finite : candidates.Finite :=
    (polyhedron_finite_faces hQ).subset (fun _ hG ↦ hG.1)
  obtain ⟨G, _hGQ, hG_minimal⟩ :=
    hcandidates_finite.exists_le_minimal hQ_candidate
  have hG_exposed : IsExposed ℝ Q G := hG_minimal.prop.1
  have hFG : F ⊂ G := hG_minimal.prop.2
  have hF_local : IsExposed ℝ G F :=
    (isExposed_iff_isExposed_of_subset hQ hG_exposed).2 ⟨hF_exposed, hFG.subset⟩
  have hF_proper_local : is_proper_face G F :=
    (is_proper_face_iff).2 ⟨hF_local, hF_nonempty, hFG⟩
  have hF_facet_local : is_facet G F := by
    rw [is_facet_iff]
    refine ⟨hF_proper_local, ?_⟩
    intro H hH_proper hFH
    by_contra hHF
    have hFH_strict : F ⊂ H := hFH.ssubset_of_ne (Ne.symm hHF)
    have hH_local : IsExposed ℝ G H := (is_proper_face_iff.mp hH_proper).1
    have hH_ambient : IsExposed ℝ Q H ∧ H ⊆ G :=
      (isExposed_iff_isExposed_of_subset hQ hG_exposed).1 hH_local
    have hH_candidate : H ∈ candidates := ⟨hH_ambient.1, hFH_strict⟩
    have hHG : H = G := Minimal.eq_of_subset hG_minimal hH_candidate hH_ambient.2
    exact (is_proper_face_iff.mp hH_proper).2.2.ne hHG
  have hG_polyhedron : is_polyhedron G :=
    isPolyhedron_of_nonempty_isExposed hQ (hF_nonempty.mono hFG.subset) hG_exposed
  rcases hG_polyhedron with ⟨m, A, b, hG_eq⟩
  change G = primal_feasible_region A b at hG_eq
  have hG_nonempty : G.Nonempty := hF_nonempty.mono hFG.subset
  have hF_local' : IsExposed ℝ (primal_feasible_region A b) F := by
    rw [← hG_eq]
    exact hF_local
  have hF_facet_local' : is_facet (primal_feasible_region A b) F := by
    rw [← hG_eq]
    exact hF_facet_local
  have hstep :=
    (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
      A b (by simpa [← hG_eq] using hG_nonempty) F hF_local').mp hF_facet_local'
  refine ⟨G, hG_exposed, hFG.subset, ?_⟩
  rw [polyhedronDim]
  have hdimF : Module.finrank ℝ (affineSpan ℝ F).direction = 0 := by
    simpa [polyhedronDim] using hF_dim
  have hstep' :
      Module.finrank ℝ (affineSpan ℝ F).direction + 1 =
        Module.finrank ℝ (affineSpan ℝ G).direction := by
    rw [hG_eq]
    exact hstep.2
  omega

/-- Count a left family by a finite right family when every left object
is incident to a right object and every right incidence fiber has a uniform bound. -/
private lemma finiteIncidenceEncard_le
    {X Y : Type*} {L : Set X} {R : Set Y} {Inc : X → Y → Prop} {c : ℕ∞}
    (hR : R.Finite)
    (hcover : ∀ x ∈ L, ∃ y ∈ R, Inc x y)
    (hfiber : ∀ y ∈ R, {x : X | x ∈ L ∧ Inc x y}.encard ≤ c) :
    L.encard ≤ c * R.encard := by
  classical
  let fiber : Y → Set X := fun y ↦ {x | x ∈ L ∧ Inc x y}
  have hsubset : L ⊆ ⋃ y ∈ hR.toFinset, fiber y := by
    intro x hx
    obtain ⟨y, hyR, hxy⟩ := hcover x hx
    simp only [Set.mem_iUnion]
    exact ⟨y, ⟨by simpa using hyR, hx, hxy⟩⟩
  calc
    L.encard ≤ (⋃ y ∈ hR.toFinset, fiber y).encard := Set.encard_mono hsubset
    _ ≤ ∑ y ∈ hR.toFinset, (fiber y).encard := Finset.set_encard_biUnion_le _ _
    _ ≤ ∑ _y ∈ hR.toFinset, c := by
      gcongr with y hy
      exact hfiber y (by simpa using hy)
    _ = c * R.encard := by
      rw [hR.encard_eq_coe_toFinset_card]
      simp [mul_comm]

/-- Zero-dimensional exposed faces are charged to one-dimensional
superfaces, with the empty face and the zero-dimensional ambient case absorbed by the additive
constant. -/
lemma zeroDimensionalExposedFaces_encard_le
    {d : ℕ} {Q : Set (Fin d → ℝ)}
    (hQ : is_polyhedron Q) :
    {F : Set (Fin d → ℝ) | IsExposed ℝ Q F ∧ polyhedronDim F = 0}.encard ≤
      2 * {G : Set (Fin d → ℝ) | IsExposed ℝ Q G ∧ polyhedronDim G = 1}.encard + 2 := by
  classical
  let zeroFaces : Set (Set (Fin d → ℝ)) :=
    {F | IsExposed ℝ Q F ∧ polyhedronDim F = 0}
  let vertices : Set (Set (Fin d → ℝ)) :=
    {F | IsExposed ℝ Q F ∧ F.Nonempty ∧ polyhedronDim F = 0}
  let edges : Set (Set (Fin d → ℝ)) :=
    {G | IsExposed ℝ Q G ∧ polyhedronDim G = 1}
  have hzero_subset : zeroFaces ⊆ ({∅} : Set (Set (Fin d → ℝ))) ∪ vertices := by
    intro F hF
    by_cases hF_nonempty : F.Nonempty
    · exact Or.inr ⟨hF.1, hF_nonempty, hF.2⟩
    · have hF_empty : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hF_nonempty
      exact Or.inl (Set.mem_singleton_iff.mpr hF_empty)
  by_cases hQ_nonempty : Q.Nonempty
  · by_cases hQ_dim_zero : polyhedronDim Q = 0
    · obtain ⟨q, hQ_singleton⟩ :=
        exists_eq_singleton_of_nonempty_finrank_direction_affineSpan_eq_zero
          hQ_nonempty (by simpa [polyhedronDim] using hQ_dim_zero)
      have hzero_small : zeroFaces ⊆ ({∅, Q} : Set (Set (Fin d → ℝ))) := by
        intro F hF
        by_cases hF_nonempty : F.Nonempty
        · right
          apply Set.Subset.antisymm hF.1.subset
          intro x hxQ
          have hxq : x = q := by simpa [hQ_singleton] using hxQ
          obtain ⟨y, hyF⟩ := hF_nonempty
          have hyq : y = q := by simpa [hQ_singleton] using hF.1.subset hyF
          simpa [hxq, hyq] using hyF
        · left
          exact Set.not_nonempty_iff_eq_empty.mp hF_nonempty
      calc
        zeroFaces.encard ≤ ({∅, Q} : Set (Set (Fin d → ℝ))).encard :=
          Set.encard_mono hzero_small
        _ ≤ 2 := by
          calc
            ({∅, Q} : Set (Set (Fin d → ℝ))).encard ≤
                ({Q} : Set (Set (Fin d → ℝ))).encard + 1 := Set.encard_insert_le _ _
            _ = 2 := by norm_num
        _ ≤ 2 * edges.encard + 2 := self_le_add_left 2 (2 * edges.encard)
    · have hQ_dim_pos : 1 ≤ polyhedronDim Q := Nat.one_le_iff_ne_zero.mpr hQ_dim_zero
      have hedges_finite : edges.Finite :=
        (polyhedron_finite_faces hQ).subset (fun _ hG ↦ hG.1)
      have hvertices_bound : vertices.encard ≤ 2 * edges.encard := by
        apply finiteIncidenceEncard_le (R := edges)
          (Inc := fun F G ↦ F ⊆ G) hedges_finite
        · intro F hF
          obtain ⟨G, hG_exposed, hFG, hG_dim⟩ :=
            exists_oneDimensional_exposed_superface hQ hF.2.1 hF.1 hF.2.2 hQ_dim_pos
          exact ⟨G, ⟨hG_exposed, hG_dim⟩, hFG⟩
        · intro G hG
          simpa only [vertices, Set.mem_ofPred_eq, and_assoc, and_left_comm, and_comm] using
            oneDimensionalExposedFace_zeroSubfaces_encard_le_two
              hQ hG.1 hG.2
      calc
        zeroFaces.encard ≤
            (({∅} : Set (Set (Fin d → ℝ))) ∪ vertices).encard :=
          Set.encard_mono hzero_subset
        _ ≤ ({∅} : Set (Set (Fin d → ℝ))).encard + vertices.encard :=
          Set.encard_union_le _ _
        _ ≤ 2 * edges.encard + 1 := by
          simpa [add_comm] using add_le_add_left hvertices_bound 1
        _ ≤ 2 * edges.encard + 2 := by
          exact add_le_add_right (show (1 : ℕ∞) ≤ 2 by norm_num) (2 * edges.encard)
  · have hQ_empty : Q = ∅ := Set.not_nonempty_iff_eq_empty.mp hQ_nonempty
    have hzero_small : zeroFaces ⊆ ({∅} : Set (Set (Fin d → ℝ))) := by
      intro F hF
      have : F = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        rintro ⟨x, hxF⟩
        have hxQ := hF.1.subset hxF
        simp [hQ_empty] at hxQ
      simp [this]
    calc
      zeroFaces.encard ≤ ({∅} : Set (Set (Fin d → ℝ))).encard :=
        Set.encard_mono hzero_small
      _ ≤ 1 := by simp
      _ ≤ 2 := by norm_num
      _ ≤ 2 * edges.encard + 2 := self_le_add_left 2 (2 * edges.encard)

/-- A nonempty exposed face of codimension two is contained in at most
two facets.  The proof restricts the active facet rows to the ambient affine direction and then
uses the two-dimensional annihilator of the face direction. -/
lemma codimTwoExposedFace_superfacets_encard_le_two
    {d : ℕ} {Q G : Set (Fin d → ℝ)}
    (hQ : is_polyhedron Q)
    (hG_nonempty : G.Nonempty)
    (hG_exposed : IsExposed ℝ Q G)
    (hcodim : polyhedronDim G + 2 = polyhedronDim Q) :
    {F : Set (Fin d → ℝ) | IsFacetOf Q F ∧ G ⊆ F}.encard ≤ (2 : ℕ∞) := by
  classical
  let facets : Set (Set (Fin d → ℝ)) :=
    {F | IsFacetOf Q F ∧ G ⊆ F}
  have hfacets_finite : facets.Finite :=
    (polyhedron_finite_faces hQ).subset (fun _ hF ↦ hF.1.2.1)
  change facets.encard ≤ (2 : ℕ∞)
  refine (Set.encard_le_coe_iff_finite_ncard_le (s := facets) (k := 2)).2
    ⟨hfacets_finite, ?_⟩
  by_contra hle
  have hthree : 2 < facets.ncard := lt_of_not_ge hle
  obtain ⟨F₁, hF₁, F₂, hF₂, F₃, hF₃, hF₁F₂, hF₁F₃, hF₂F₃⟩ :=
    (Set.two_lt_ncard (s := facets) hfacets_finite).mp hthree
  rcases hQ with ⟨m, A, b, rfl⟩
  rcases exists_equivalent_row_irredundant_representation A b with
    ⟨A', b', hsystem, hirredundant⟩
  have hP_nonempty : (primal_feasible_region A' b').Nonempty := by
    rw [hsystem]
    exact hG_nonempty.mono hG_exposed.subset
  have hG_exposed' : IsExposed ℝ (primal_feasible_region A' b') G := by
    rw [hsystem]
    exact hG_exposed
  have hF₁' : IsFacetOf (primal_feasible_region A' b') F₁ := by
    rw [hsystem]
    exact hF₁.1
  have hF₂' : IsFacetOf (primal_feasible_region A' b') F₂ := by
    rw [hsystem]
    exact hF₂.1
  have hF₃' : IsFacetOf (primal_feasible_region A' b') F₃ := by
    rw [hsystem]
    exact hF₃.1
  have hfacet₁ : is_facet (primal_feasible_region A' b') F₁ :=
    (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
      A' b' hP_nonempty F₁ hF₁'.2.1).2 ⟨hF₁'.1, hF₁'.2.2⟩
  have hfacet₂ : is_facet (primal_feasible_region A' b') F₂ :=
    (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
      A' b' hP_nonempty F₂ hF₂'.2.1).2 ⟨hF₂'.1, hF₂'.2.2⟩
  have hfacet₃ : is_facet (primal_feasible_region A' b') F₃ :=
    (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
      A' b' hP_nonempty F₃ hF₃'.2.1).2 ⟨hF₃'.1, hF₃'.2.2⟩
  obtain ⟨j₁, hj₁⟩ :=
    exists_eq_active_constraint_face_singleton_of_is_facet A' b' hP_nonempty F₁ hfacet₁
  obtain ⟨j₂, hj₂⟩ :=
    exists_eq_active_constraint_face_singleton_of_is_facet A' b' hP_nonempty F₂ hfacet₂
  obtain ⟨j₃, hj₃⟩ :=
    exists_eq_active_constraint_face_singleton_of_is_facet A' b' hP_nonempty F₃ hfacet₃
  have hj₁j₂ : j₁.1 ≠ j₂.1 := by
    intro h
    apply hF₁F₂
    rw [hj₁, hj₂, h]
  have hj₁j₃ : j₁.1 ≠ j₃.1 := by
    intro h
    apply hF₁F₃
    rw [hj₁, hj₃, h]
  have hj₂j₃ : j₂.1 ≠ j₃.1 := by
    intro h
    apply hF₂F₃
    rw [hj₂, hj₃, h]
  have hj₁_notImplicit : ¬ is_implicit_equality A' b' j₁.1 :=
    (mem_remaining_inequality_indices_iff A' b' j₁.1).1 j₁.2
  have hj₂_notImplicit : ¬ is_implicit_equality A' b' j₂.1 :=
    (mem_remaining_inequality_indices_iff A' b' j₂.1).1 j₂.2
  have hj₃_notImplicit : ¬ is_implicit_equality A' b' j₃.1 :=
    (mem_remaining_inequality_indices_iff A' b' j₃.1).1 j₃.2
  obtain ⟨x₁, hx₁face, hx₁strict⟩ :=
    exists_mem_singleton_face_strict_on_other_rows
      A' b' j₁.1 hP_nonempty (hirredundant j₁.1 hj₁_notImplicit)
  obtain ⟨x₂, hx₂face, hx₂strict⟩ :=
    exists_mem_singleton_face_strict_on_other_rows
      A' b' j₂.1 hP_nonempty (hirredundant j₂.1 hj₂_notImplicit)
  obtain ⟨x₃, hx₃face, hx₃strict⟩ :=
    exists_mem_singleton_face_strict_on_other_rows
      A' b' j₃.1 hP_nonempty (hirredundant j₃.1 hj₃_notImplicit)
  obtain ⟨x₀, hx₀G⟩ := hG_nonempty
  have hG₁ : G ⊆ active_constraint_face A' b' ({j₁.1} : Set (Fin m)) := by
    rw [← hj₁]
    exact hF₁.2
  have hG₂ : G ⊆ active_constraint_face A' b' ({j₂.1} : Set (Fin m)) := by
    rw [← hj₂]
    exact hF₂.2
  have hG₃ : G ⊆ active_constraint_face A' b' ({j₃.1} : Set (Fin m)) := by
    rw [← hj₃]
    exact hF₃.2
  let DP : Submodule ℝ (Fin d → ℝ) :=
    (affineSpan ℝ (primal_feasible_region A' b')).direction
  let DG : Submodule ℝ (Fin d → ℝ) := (affineSpan ℝ G).direction
  have hDGDP : DG ≤ DP := by
    exact AffineSubspace.direction_le (affineSpan_mono ℝ hG_exposed'.subset)
  let DG' : Submodule ℝ DP := DG.comap DP.subtype
  let W : Submodule ℝ (Module.Dual ℝ DP) := DG'.dualAnnihilator
  have hDG'_finrank : Module.finrank ℝ DG' = Module.finrank ℝ DG := by
    have hmap : DG'.map DP.subtype = DG := by
      dsimp [DG']
      rw [Submodule.map_comap_subtype, inf_of_le_right hDGDP]
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have hW_finrank : Module.finrank ℝ W = 2 := by
    have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq DG'
    have hcodim' : Module.finrank ℝ DG + 2 = Module.finrank ℝ DP := by
      have hcodimQ' :
          polyhedronDim G + 2 = polyhedronDim (primal_feasible_region A' b') := by
        rw [hsystem]
        exact hcodim
      simpa [polyhedronDim, DG, DP] using hcodimQ'
    dsimp [W] at ⊢
    omega
  have hrow_mem (j : Fin m)
      (hGj : G ⊆ active_constraint_face A' b' ({j} : Set (Fin m))) :
      ((dotProductStrongDual (A' j)).toLinearMap.domRestrict DP) ∈
        DG'.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    have hzDG : ((z : DP) : Fin d → ℝ) ∈ DG := by
      simpa [DG'] using hz
    have hx₀aff : x₀ ∈ affineSpan ℝ G := subset_affineSpan ℝ G hx₀G
    rw [AffineSubspace.mem_direction_iff_eq_vsub_right hx₀aff] at hzDG
    rcases hzDG with ⟨y, hyAff, hyz⟩
    have hGhyper : G ⊆ {x : Fin d → ℝ | A' j ⬝ᵥ x = b' j} := by
      intro x hxG
      exact (mem_active_constraint_face_iff.mp (hGj hxG)).1 j (by simp)
    have hAffHyper := affineSpan_subset_hyperplane_of_subset hGhyper
    have hyRow : A' j ⬝ᵥ y = b' j := hAffHyper hyAff
    have hx₀Row : A' j ⬝ᵥ x₀ = b' j := hAffHyper hx₀aff
    simp only [LinearMap.domRestrict_apply]
    rw [hyz]
    exact (show dotProductStrongDual (A' j) (y -ᵥ x₀) = 0 by
      simp [dotProductStrongDual_apply, vsub_eq_sub, hyRow, hx₀Row])
  let row₁ : W := ⟨(dotProductStrongDual (A' j₁.1)).toLinearMap.domRestrict DP,
    hrow_mem j₁.1 hG₁⟩
  let row₂ : W := ⟨(dotProductStrongDual (A' j₂.1)).toLinearMap.domRestrict DP,
    hrow_mem j₂.1 hG₂⟩
  let row₃ : W := ⟨(dotProductStrongDual (A' j₃.1)).toLinearMap.domRestrict DP,
    hrow_mem j₃.1 hG₃⟩
  have hx₁P : x₁ ∈ primal_feasible_region A' b' :=
    mem_polyhedron_of_mem_active_constraint_face hx₁face
  have hx₂P : x₂ ∈ primal_feasible_region A' b' :=
    mem_polyhedron_of_mem_active_constraint_face hx₂face
  have hx₃P : x₃ ∈ primal_feasible_region A' b' :=
    mem_polyhedron_of_mem_active_constraint_face hx₃face
  have hx₀P : x₀ ∈ primal_feasible_region A' b' := hG_exposed'.subset hx₀G
  have hdiff_mem (x : Fin d → ℝ) (hx : x ∈ primal_feasible_region A' b') :
      x - x₀ ∈ DP := by
    simpa [DP, vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hx₀P)
  let evalAt (x : Fin d → ℝ) (hx : x ∈ primal_feasible_region A' b') :
      Module.Dual ℝ W :=
    (Module.Dual.eval ℝ DP ⟨x - x₀, hdiff_mem x hx⟩).domRestrict W
  have heval (x : Fin d → ℝ) (hx : x ∈ primal_feasible_region A' b')
      (j : Fin m) (hGj : G ⊆ active_constraint_face A' b' ({j} : Set (Fin m))) :
      evalAt x hx ⟨(dotProductStrongDual (A' j)).toLinearMap.domRestrict DP,
          hrow_mem j hGj⟩ =
        (A' *ᵥ x) j - b' j := by
    have hx₀Row : (A' *ᵥ x₀) j = b' j :=
      (mem_active_constraint_face_iff.mp (hGj hx₀G)).1 j (by simp)
    have hx₀RowDot : A' j ⬝ᵥ x₀ = b' j := by
      simpa [Matrix.mulVec] using hx₀Row
    simp [evalAt, dotProductStrongDual_apply, Matrix.mulVec, hx₀RowDot]
  have hx₁eq : (A' *ᵥ x₁) j₁.1 = b' j₁.1 :=
    (mem_active_constraint_face_iff.mp hx₁face).1 j₁.1 (by simp)
  have hx₂eq : (A' *ᵥ x₂) j₂.1 = b' j₂.1 :=
    (mem_active_constraint_face_iff.mp hx₂face).1 j₂.1 (by simp)
  have hx₃eq : (A' *ᵥ x₃) j₃.1 = b' j₃.1 :=
    (mem_active_constraint_face_iff.mp hx₃face).1 j₃.1 (by simp)
  have h₁₂ : (A' *ᵥ x₁) j₂.1 < b' j₂.1 :=
    hx₁strict j₂.1 (Ne.symm hj₁j₂) hj₂_notImplicit
  have h₁₃ : (A' *ᵥ x₁) j₃.1 < b' j₃.1 :=
    hx₁strict j₃.1 (Ne.symm hj₁j₃) hj₃_notImplicit
  have h₂₁ : (A' *ᵥ x₂) j₁.1 < b' j₁.1 :=
    hx₂strict j₁.1 hj₁j₂ hj₁_notImplicit
  have h₂₃ : (A' *ᵥ x₂) j₃.1 < b' j₃.1 :=
    hx₂strict j₃.1 (Ne.symm hj₂j₃) hj₃_notImplicit
  have h₃₁ : (A' *ᵥ x₃) j₁.1 < b' j₁.1 :=
    hx₃strict j₁.1 hj₁j₃ hj₁_notImplicit
  have h₃₂ : (A' *ᵥ x₃) j₂.1 < b' j₂.1 :=
    hx₃strict j₂.1 hj₂j₃ hj₂_notImplicit
  have he₁₁ : evalAt x₁ hx₁P row₁ = 0 := by
    dsimp only [row₁]
    rw [heval x₁ hx₁P j₁.1 hG₁]
    exact sub_eq_zero.mpr hx₁eq
  have he₂₁ : evalAt x₂ hx₂P row₁ < 0 := by
    dsimp only [row₁]
    rw [heval x₂ hx₂P j₁.1 hG₁]
    exact sub_neg.mpr h₂₁
  have he₃₁ : evalAt x₃ hx₃P row₁ < 0 := by
    dsimp only [row₁]
    rw [heval x₃ hx₃P j₁.1 hG₁]
    exact sub_neg.mpr h₃₁
  have he₁₂ : evalAt x₁ hx₁P row₂ < 0 := by
    dsimp only [row₂]
    rw [heval x₁ hx₁P j₂.1 hG₂]
    exact sub_neg.mpr h₁₂
  have he₂₂ : evalAt x₂ hx₂P row₂ = 0 := by
    dsimp only [row₂]
    rw [heval x₂ hx₂P j₂.1 hG₂]
    exact sub_eq_zero.mpr hx₂eq
  have he₃₂ : evalAt x₃ hx₃P row₂ < 0 := by
    dsimp only [row₂]
    rw [heval x₃ hx₃P j₂.1 hG₂]
    exact sub_neg.mpr h₃₂
  have he₁₃ : evalAt x₁ hx₁P row₃ < 0 := by
    dsimp only [row₃]
    rw [heval x₁ hx₁P j₃.1 hG₃]
    exact sub_neg.mpr h₁₃
  have he₂₃ : evalAt x₂ hx₂P row₃ < 0 := by
    dsimp only [row₃]
    rw [heval x₂ hx₂P j₃.1 hG₃]
    exact sub_neg.mpr h₂₃
  have he₃₃ : evalAt x₃ hx₃P row₃ = 0 := by
    dsimp only [row₃]
    rw [heval x₃ hx₃P j₃.1 hG₃]
    exact sub_eq_zero.mpr hx₃eq
  -- The three strict-row witnesses give the forbidden sign pattern in a two-dimensional space.
  exact three_functionals_not_pairwise_exclusive hW_finrank.le
    (evalAt x₁ hx₁P) (evalAt x₂ hx₂P) (evalAt x₃ hx₃P)
    row₁ row₂ row₃ he₁₁ he₂₁ he₃₁ he₁₂ he₂₂ he₃₂ he₁₃ he₂₃ he₃₃

/-- If `L ≤ D` has codimension at most one in `D`, then the annihilator
of `L` inside the dual of `D` has dimension at most one. -/
private lemma dualAnnihilator_finrank_le_one
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (D L : Submodule ℝ V) (hLD : L ≤ D)
    (hdim : Module.finrank ℝ D ≤ Module.finrank ℝ L + 1) :
    Module.finrank ℝ ((L.comap D.subtype).dualAnnihilator) ≤ 1 := by
  let L' : Submodule ℝ D := L.comap D.subtype
  have hmap : L'.map D.subtype = L := by
    dsimp [L']
    rw [Submodule.map_comap_subtype, inf_of_le_right hLD]
  have hL'_finrank : Module.finrank ℝ L' = Module.finrank ℝ L := by
    rw [← hmap, Submodule.finrank_map_subtype_eq]
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq L'
  -- The annihilator dimension is exactly the remaining codimension.
  dsimp [L'] at hL'_finrank hann ⊢
  omega

/-- Three affine boundary points in the dual of a space of dimension at
most one cannot be mutually exclusive for three evaluation functionals. -/
private lemma threeDualAffinePoints_not_pairwise_exclusive
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V ≤ 1)
    (row₁ row₂ row₃ : V) (r₁ r₂ r₃ : ℝ)
    (f₁ f₂ f₃ : Module.Dual ℝ V) (hf₁f₂ : f₁ ≠ f₂)
    (h₁₁ : f₁ row₁ = r₁) (h₁₂ : f₁ row₂ < r₂) (h₁₃ : f₁ row₃ < r₃)
    (h₂₁ : f₂ row₁ < r₁) (h₂₂ : f₂ row₂ = r₂) (h₂₃ : f₂ row₃ < r₃)
    (h₃₁ : f₃ row₁ < r₁) (h₃₂ : f₃ row₂ < r₂) (h₃₃ : f₃ row₃ = r₃) : False := by
  -- Evaluate at the three rows and invoke the one-dimensional affine obstruction.
  apply three_affine_functionals_not_pairwise_exclusive
    (dual_finrank_le_one_of_finrank_le_one hdim)
    (Module.Dual.eval ℝ V row₁) (Module.Dual.eval ℝ V row₂)
    (Module.Dual.eval ℝ V row₃) r₁ r₂ r₃ f₁ f₂ f₃ hf₁f₂
  · simpa only [Module.Dual.eval_apply] using h₁₁
  · simpa only [Module.Dual.eval_apply] using h₁₂
  · simpa only [Module.Dual.eval_apply] using h₁₃
  · simpa only [Module.Dual.eval_apply] using h₂₁
  · simpa only [Module.Dual.eval_apply] using h₂₂
  · simpa only [Module.Dual.eval_apply] using h₂₃
  · simpa only [Module.Dual.eval_apply] using h₃₁
  · simpa only [Module.Dual.eval_apply] using h₃₂
  · simpa only [Module.Dual.eval_apply] using h₃₃

/-- Three distinct active rows cannot have mutually exclusive tight
points when the polyhedron modulo its lineality has dimension at most one. -/
private lemma threeActiveRows_impossible_of_smallQuotient
    {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    (hdim : polyhedronDim (primal_feasible_region A b) ≤
      Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) + 1)
    {j₁ j₂ j₃ : Fin m}
    (hj₁j₂ : j₁ ≠ j₂) (hj₁j₃ : j₁ ≠ j₃) (hj₂j₃ : j₂ ≠ j₃)
    (hj₁_notImplicit : ¬ is_implicit_equality A b j₁)
    (hj₂_notImplicit : ¬ is_implicit_equality A b j₂)
    (hj₃_notImplicit : ¬ is_implicit_equality A b j₃)
    {x₁ x₂ x₃ : Fin d → ℝ}
    (hx₁face : x₁ ∈ active_constraint_face A b ({j₁} : Set (Fin m)))
    (hx₂face : x₂ ∈ active_constraint_face A b ({j₂} : Set (Fin m)))
    (hx₃face : x₃ ∈ active_constraint_face A b ({j₃} : Set (Fin m)))
    (hx₁strict : ∀ i : Fin m, i ≠ j₁ → ¬ is_implicit_equality A b i → (A *ᵥ x₁) i < b i)
    (hx₂strict : ∀ i : Fin m, i ≠ j₂ → ¬ is_implicit_equality A b i → (A *ᵥ x₂) i < b i)
    (hx₃strict : ∀ i : Fin m, i ≠ j₃ → ¬ is_implicit_equality A b i → (A *ᵥ x₃) i < b i) :
    False := by
  obtain ⟨x₀, hx₀P⟩ := hP_nonempty
  let DP : Submodule ℝ (Fin d → ℝ) :=
    (affineSpan ℝ (primal_feasible_region A b)).direction
  let L : Submodule ℝ (Fin d → ℝ) := linealitySubmodule ℝ (primal_feasible_region A b)
  have hLDP : L ≤ DP :=
    linealitySubmodule_le_direction_of_nonempty_set ⟨x₀, hx₀P⟩
  let L' : Submodule ℝ DP := L.comap DP.subtype
  let W : Submodule ℝ (Module.Dual ℝ DP) := L'.dualAnnihilator
  have hdimDP : Module.finrank ℝ DP ≤ Module.finrank ℝ L + 1 := by
    simpa [polyhedronDim, DP, L] using hdim
  have hW_finrank : Module.finrank ℝ W ≤ 1 := by
    simpa only [W, L'] using dualAnnihilator_finrank_le_one DP L hLDP hdimDP
  have hrow_mem (j : Fin m) :
      ((dotProductStrongDual (A j)).toLinearMap.domRestrict DP) ∈
        L'.dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    have hzL : ((z : DP) : Fin d → ℝ) ∈ L := by
      simpa [L'] using hz
    rw [mem_linealitySubmodule_iff,
      linealitySpace_primal_feasible_region_eq_kernel A b ⟨x₀, hx₀P⟩] at hzL
    have hzRow : (A *ᵥ ((z : DP) : Fin d → ℝ)) j = 0 := congrFun hzL j
    simpa [Matrix.mulVec, dotProductStrongDual_apply] using hzRow
  let row₁ : W :=
    ⟨(dotProductStrongDual (A j₁)).toLinearMap.domRestrict DP, hrow_mem j₁⟩
  let row₂ : W :=
    ⟨(dotProductStrongDual (A j₂)).toLinearMap.domRestrict DP, hrow_mem j₂⟩
  let row₃ : W :=
    ⟨(dotProductStrongDual (A j₃)).toLinearMap.domRestrict DP, hrow_mem j₃⟩
  have hx₁P : x₁ ∈ primal_feasible_region A b :=
    mem_polyhedron_of_mem_active_constraint_face hx₁face
  have hx₂P : x₂ ∈ primal_feasible_region A b :=
    mem_polyhedron_of_mem_active_constraint_face hx₂face
  have hx₃P : x₃ ∈ primal_feasible_region A b :=
    mem_polyhedron_of_mem_active_constraint_face hx₃face
  have hdiff_mem (x : Fin d → ℝ) (hx : x ∈ primal_feasible_region A b) : x - x₀ ∈ DP := by
    simpa [DP, vsub_eq_sub] using
      AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hx₀P)
  let evalAt (x : Fin d → ℝ) (hx : x ∈ primal_feasible_region A b) : Module.Dual ℝ W :=
    (Module.Dual.eval ℝ DP ⟨x - x₀, hdiff_mem x hx⟩).domRestrict W
  have heval (x : Fin d → ℝ) (hx : x ∈ primal_feasible_region A b) (j : Fin m) :
      evalAt x hx ⟨(dotProductStrongDual (A j)).toLinearMap.domRestrict DP, hrow_mem j⟩ =
        (A *ᵥ x) j - (A *ᵥ x₀) j := by
    simp [evalAt, dotProductStrongDual_apply, Matrix.mulVec]
  let r₁ : ℝ := b j₁ - (A *ᵥ x₀) j₁
  let r₂ : ℝ := b j₂ - (A *ᵥ x₀) j₂
  let r₃ : ℝ := b j₃ - (A *ᵥ x₀) j₃
  have hx₁eq : (A *ᵥ x₁) j₁ = b j₁ :=
    (mem_active_constraint_face_iff.mp hx₁face).1 j₁ (by simp)
  have hx₂eq : (A *ᵥ x₂) j₂ = b j₂ :=
    (mem_active_constraint_face_iff.mp hx₂face).1 j₂ (by simp)
  have hx₃eq : (A *ᵥ x₃) j₃ = b j₃ :=
    (mem_active_constraint_face_iff.mp hx₃face).1 j₃ (by simp)
  have h₁₂ : (A *ᵥ x₁) j₂ < b j₂ := hx₁strict j₂ (Ne.symm hj₁j₂) hj₂_notImplicit
  have h₁₃ : (A *ᵥ x₁) j₃ < b j₃ := hx₁strict j₃ (Ne.symm hj₁j₃) hj₃_notImplicit
  have h₂₁ : (A *ᵥ x₂) j₁ < b j₁ := hx₂strict j₁ hj₁j₂ hj₁_notImplicit
  have h₂₃ : (A *ᵥ x₂) j₃ < b j₃ := hx₂strict j₃ (Ne.symm hj₂j₃) hj₃_notImplicit
  have h₃₁ : (A *ᵥ x₃) j₁ < b j₁ := hx₃strict j₁ hj₁j₃ hj₁_notImplicit
  have h₃₂ : (A *ᵥ x₃) j₂ < b j₂ := hx₃strict j₂ hj₂j₃ hj₂_notImplicit
  have he₁₁ : evalAt x₁ hx₁P row₁ = r₁ := by
    dsimp only [row₁, r₁]
    rw [heval x₁ hx₁P j₁]
    linarith
  have he₂₁ : evalAt x₂ hx₂P row₁ < r₁ := by
    dsimp only [row₁, r₁]
    rw [heval x₂ hx₂P j₁]
    linarith
  have he₃₁ : evalAt x₃ hx₃P row₁ < r₁ := by
    dsimp only [row₁, r₁]
    rw [heval x₃ hx₃P j₁]
    linarith
  have he₁₂ : evalAt x₁ hx₁P row₂ < r₂ := by
    dsimp only [row₂, r₂]
    rw [heval x₁ hx₁P j₂]
    linarith
  have he₂₂ : evalAt x₂ hx₂P row₂ = r₂ := by
    dsimp only [row₂, r₂]
    rw [heval x₂ hx₂P j₂]
    linarith
  have he₃₂ : evalAt x₃ hx₃P row₂ < r₂ := by
    dsimp only [row₂, r₂]
    rw [heval x₃ hx₃P j₂]
    linarith
  have he₁₃ : evalAt x₁ hx₁P row₃ < r₃ := by
    dsimp only [row₃, r₃]
    rw [heval x₁ hx₁P j₃]
    linarith
  have he₂₃ : evalAt x₂ hx₂P row₃ < r₃ := by
    dsimp only [row₃, r₃]
    rw [heval x₂ hx₂P j₃]
    linarith
  have he₃₃ : evalAt x₃ hx₃P row₃ = r₃ := by
    dsimp only [row₃, r₃]
    rw [heval x₃ hx₃P j₃]
    linarith
  have heval₁_ne_eval₂ : evalAt x₁ hx₁P ≠ evalAt x₂ hx₂P := by
    intro heq
    have h₁ := congrArg (fun f : Module.Dual ℝ W ↦ f row₁) heq
    linarith
  -- The restricted rows would realize three mutually exclusive affine boundary points.
  exact threeDualAffinePoints_not_pairwise_exclusive hW_finrank row₁ row₂ row₃ r₁ r₂ r₃
    (evalAt x₁ hx₁P) (evalAt x₂ hx₂P) (evalAt x₃ hx₃P) heval₁_ne_eval₂
    he₁₁ he₁₂ he₁₃ he₂₁ he₂₂ he₂₃ he₃₁ he₃₂ he₃₃

/-- A nonempty polyhedron whose quotient by lineality has dimension at
most one has at most two facets. -/
lemma facets_encard_le_two_of_small_lineality_quotient
    {d : ℕ} {Q : Set (Fin d → ℝ)}
    (hQ : is_polyhedron Q) (hQ_nonempty : Q.Nonempty)
    (hdim : polyhedronDim Q ≤ Module.finrank ℝ (linealitySubmodule ℝ Q) + 1) :
    {F : Set (Fin d → ℝ) | IsFacetOf Q F}.encard ≤ (2 : ℕ∞) := by
  classical
  let facets : Set (Set (Fin d → ℝ)) := {F | IsFacetOf Q F}
  have hfacets_finite : facets.Finite :=
    (polyhedron_finite_faces hQ).subset (fun _ hF ↦ hF.2.1)
  change facets.encard ≤ (2 : ℕ∞)
  refine (Set.encard_le_coe_iff_finite_ncard_le (s := facets) (k := 2)).2
    ⟨hfacets_finite, ?_⟩
  by_contra hle
  have hthree : 2 < facets.ncard := lt_of_not_ge hle
  obtain ⟨F₁, hF₁, F₂, hF₂, F₃, hF₃, hF₁F₂, hF₁F₃, hF₂F₃⟩ :=
    (Set.two_lt_ncard (s := facets) hfacets_finite).mp hthree
  rcases hQ with ⟨m, A, b, rfl⟩
  rcases exists_equivalent_row_irredundant_representation A b with
    ⟨A', b', hsystem, hirredundant⟩
  have hP_nonempty : (primal_feasible_region A' b').Nonempty := by
    rwa [hsystem]
  have hdim' :
      polyhedronDim (primal_feasible_region A' b') ≤
        Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A' b')) + 1 := by
    rw [hsystem]
    exact hdim
  have hF₁' : IsFacetOf (primal_feasible_region A' b') F₁ := by
    rw [hsystem]
    exact hF₁
  have hF₂' : IsFacetOf (primal_feasible_region A' b') F₂ := by
    rw [hsystem]
    exact hF₂
  have hF₃' : IsFacetOf (primal_feasible_region A' b') F₃ := by
    rw [hsystem]
    exact hF₃
  have hfacet₁ : is_facet (primal_feasible_region A' b') F₁ :=
    (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
      A' b' hP_nonempty F₁ hF₁'.2.1).2 ⟨hF₁'.1, hF₁'.2.2⟩
  have hfacet₂ : is_facet (primal_feasible_region A' b') F₂ :=
    (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
      A' b' hP_nonempty F₂ hF₂'.2.1).2 ⟨hF₂'.1, hF₂'.2.2⟩
  have hfacet₃ : is_facet (primal_feasible_region A' b') F₃ :=
    (is_facet_iff_nonempty_finrank_direction_affineSpan_add_one_eq
      A' b' hP_nonempty F₃ hF₃'.2.1).2 ⟨hF₃'.1, hF₃'.2.2⟩
  obtain ⟨j₁, hj₁⟩ :=
    exists_eq_active_constraint_face_singleton_of_is_facet A' b' hP_nonempty F₁ hfacet₁
  obtain ⟨j₂, hj₂⟩ :=
    exists_eq_active_constraint_face_singleton_of_is_facet A' b' hP_nonempty F₂ hfacet₂
  obtain ⟨j₃, hj₃⟩ :=
    exists_eq_active_constraint_face_singleton_of_is_facet A' b' hP_nonempty F₃ hfacet₃
  have hj₁j₂ : j₁.1 ≠ j₂.1 := by
    intro h
    apply hF₁F₂
    rw [hj₁, hj₂, h]
  have hj₁j₃ : j₁.1 ≠ j₃.1 := by
    intro h
    apply hF₁F₃
    rw [hj₁, hj₃, h]
  have hj₂j₃ : j₂.1 ≠ j₃.1 := by
    intro h
    apply hF₂F₃
    rw [hj₂, hj₃, h]
  have hj₁_notImplicit : ¬ is_implicit_equality A' b' j₁.1 :=
    (mem_remaining_inequality_indices_iff A' b' j₁.1).1 j₁.2
  have hj₂_notImplicit : ¬ is_implicit_equality A' b' j₂.1 :=
    (mem_remaining_inequality_indices_iff A' b' j₂.1).1 j₂.2
  have hj₃_notImplicit : ¬ is_implicit_equality A' b' j₃.1 :=
    (mem_remaining_inequality_indices_iff A' b' j₃.1).1 j₃.2
  obtain ⟨x₁, hx₁face, hx₁strict⟩ :=
    exists_mem_singleton_face_strict_on_other_rows
      A' b' j₁.1 hP_nonempty (hirredundant j₁.1 hj₁_notImplicit)
  obtain ⟨x₂, hx₂face, hx₂strict⟩ :=
    exists_mem_singleton_face_strict_on_other_rows
      A' b' j₂.1 hP_nonempty (hirredundant j₂.1 hj₂_notImplicit)
  obtain ⟨x₃, hx₃face, hx₃strict⟩ :=
    exists_mem_singleton_face_strict_on_other_rows
      A' b' j₃.1 hP_nonempty (hirredundant j₃.1 hj₃_notImplicit)
  -- Apply the lineality quotient obstruction to the three strict witnesses.
  exact threeActiveRows_impossible_of_smallQuotient A' b' hP_nonempty hdim'
    hj₁j₂ hj₁j₃ hj₂j₃ hj₁_notImplicit hj₂_notImplicit hj₃_notImplicit
    hx₁face hx₂face hx₃face hx₁strict hx₂strict hx₃strict

/-- Exposed faces in the two ambient top ranks are controlled by
codimension-two faces.  The ambient face costs one; facets are either the two boundary facets of
a one-dimensional quotient or are charged to a codimension-two subface. -/
lemma ambientTopExposedFaces_encard_le
    {d : ℕ} {Q : Set (Fin d → ℝ)}
    (hQ : is_polyhedron Q) (hd : 3 ≤ d) :
    {F : Set (Fin d → ℝ) | IsExposed ℝ Q F ∧ d - 1 ≤ polyhedronDim F}.encard ≤
      2 * {G : Set (Fin d → ℝ) | IsExposed ℝ Q G ∧ polyhedronDim G = d - 2}.encard + 3 := by
  classical
  let topFaces : Set (Set (Fin d → ℝ)) :=
    {F | IsExposed ℝ Q F ∧ d - 1 ≤ polyhedronDim F}
  let facets : Set (Set (Fin d → ℝ)) := {F | IsFacetOf Q F}
  let ridges : Set (Set (Fin d → ℝ)) :=
    {G | IsExposed ℝ Q G ∧ polyhedronDim G = d - 2}
  have hEmptyDim : polyhedronDim (∅ : Set (Fin d → ℝ)) = 0 := by
    rw [polyhedronDim, (affineSpan_eq_bot (k := ℝ) (s := (∅ : Set (Fin d → ℝ)))).2 rfl,
      AffineSubspace.direction_bot, finrank_bot]
  have hQdim_le_d : polyhedronDim Q ≤ d := by
    rw [polyhedronDim]
    have hmono := Submodule.finrank_mono
      (show (affineSpan ℝ Q).direction ≤ (⊤ : Submodule ℝ (Fin d → ℝ)) from le_top)
    calc
      Module.finrank ℝ (affineSpan ℝ Q).direction ≤ Module.finrank ℝ (Fin d → ℝ) := by
        simpa only [finrank_top] using hmono
      _ = d := by simp
  by_cases hfull : polyhedronDim Q = d
  · have hQ_nonempty : Q.Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro hQempty
      rw [hQempty, hEmptyDim] at hfull
      omega
    have htop_subset : topFaces ⊆ ({Q} : Set (Set (Fin d → ℝ))) ∪ facets := by
      intro F hF
      by_cases hFQ : F = Q
      · exact Or.inl (Set.mem_singleton_iff.mpr hFQ)
      · have hF_nonempty : F.Nonempty := by
          apply Set.nonempty_iff_ne_empty.mpr
          intro hFempty
          have hFdim_lower : d - 1 ≤ polyhedronDim F := hF.2
          rw [hFempty, hEmptyDim] at hFdim_lower
          omega
        have hFproper : F ⊂ Q := hF.1.subset.ssubset_of_ne hFQ
        have hdim_le :=
          finrank_direction_affineSpan_le_sub_one_of_ssubset
            hQ hF.1 (IsExposed.refl Q) hFproper
        have hcodim : polyhedronDim F + 1 = polyhedronDim Q := by
          have hFdim_lower : d - 1 ≤ polyhedronDim F := hF.2
          simp only [polyhedronDim] at hdim_le hFdim_lower hfull ⊢
          omega
        exact Or.inr ((isFacetOf_iff).2 ⟨hF_nonempty, hF.1, hcodim⟩)
    have htop_count : topFaces.encard ≤ 1 + facets.encard := by
      calc
        topFaces.encard ≤ (({Q} : Set (Set (Fin d → ℝ))) ∪ facets).encard :=
          Set.encard_mono htop_subset
        _ ≤ ({Q} : Set (Set (Fin d → ℝ))).encard + facets.encard :=
          Set.encard_union_le _ _
        _ = 1 + facets.encard := by rw [Set.encard_singleton]
    by_cases hlineality :
        Module.finrank ℝ (linealitySubmodule ℝ Q) ≤ d - 2
    · obtain ⟨m, A, b, hQeq⟩ := hQ
      change Q = primal_feasible_region A b at hQeq
      have hfacets_finite : facets.Finite :=
        (polyhedron_finite_faces ⟨m, A, b, hQeq⟩).subset (fun _ hF ↦ hF.2.1)
      have hridges_finite : ridges.Finite :=
        (polyhedron_finite_faces ⟨m, A, b, hQeq⟩).subset (fun _ hG ↦ hG.1)
      have hfacets_bound : facets.encard ≤ 2 * ridges.encard := by
        apply finiteIncidenceEncard_le (R := ridges) (Inc := fun F G ↦ G ⊆ F)
          hridges_finite
        · intro F hF
          have hFdim : Module.finrank ℝ (affineSpan ℝ F).direction = d - 1 := by
            have hcodim := (isFacetOf_iff.mp hF).2.2
            simpa [polyhedronDim] using (show polyhedronDim F = d - 1 by
              simp only [polyhedronDim] at hcodim hfull ⊢
              omega)
          have hlineality' :
              Module.finrank ℝ (linealitySubmodule ℝ (primal_feasible_region A b)) ≤ d - 2 := by
            rw [← hQeq]
            exact hlineality
          have hkF : d - 2 ≤ Module.finrank ℝ (affineSpan ℝ F).direction := by omega
          have hF_exposed' : IsExposed ℝ (primal_feasible_region A b) F := by
            rw [← hQeq]
            exact (isFacetOf_iff.mp hF).2.1
          obtain ⟨G, hG_nonempty, hG_exposed, hGF, hGdim⟩ :=
            exists_nonempty_face_of_finrank_between_lineality_and_exposed_face
              A b F (isFacetOf_iff.mp hF).1 hF_exposed' (d - 2) hlineality' hkF
          refine ⟨G, ?_, hGF⟩
          constructor
          · rw [hQeq]
            exact hG_exposed
          · simpa [polyhedronDim] using hGdim
        · intro G hG
          have hG_nonempty : G.Nonempty := by
            apply Set.nonempty_iff_ne_empty.mpr
            intro hGempty
            have hGdim_eq : polyhedronDim G = d - 2 := hG.2
            rw [hGempty, hEmptyDim] at hGdim_eq
            omega
          have hcodimG : polyhedronDim G + 2 = polyhedronDim Q := by
            have hGdim_eq : polyhedronDim G = d - 2 := hG.2
            omega
          simpa only [facets, Set.mem_ofPred_eq] using
            codimTwoExposedFace_superfacets_encard_le_two
              ⟨m, A, b, hQeq⟩ hG_nonempty hG.1 hcodimG
      calc
        topFaces.encard ≤ 1 + facets.encard := htop_count
        _ ≤ 1 + 2 * ridges.encard := by gcongr
        _ ≤ 2 * ridges.encard + 3 := by
          simpa [add_comm] using
            add_le_add_left (show (1 : ℕ∞) ≤ 3 by norm_num) (2 * ridges.encard)
    · have hlineality_ge : d - 1 ≤ Module.finrank ℝ (linealitySubmodule ℝ Q) := by omega
      have hquotient_dim :
          polyhedronDim Q ≤ Module.finrank ℝ (linealitySubmodule ℝ Q) + 1 := by omega
      have hfacets_bound : facets.encard ≤ (2 : ℕ∞) := by
        simpa only [facets] using
          facets_encard_le_two_of_small_lineality_quotient
            hQ hQ_nonempty hquotient_dim
      calc
        topFaces.encard ≤ 1 + facets.encard := htop_count
        _ ≤ 1 + 2 := by gcongr
        _ ≤ 2 * ridges.encard + 3 := by
          norm_num
  · have hQdim_le : polyhedronDim Q ≤ d - 1 := by omega
    have htop_subset : topFaces ⊆ ({Q} : Set (Set (Fin d → ℝ))) := by
      intro F hF
      have hFdim_le_Q : polyhedronDim F ≤ polyhedronDim Q := by
        rw [polyhedronDim, polyhedronDim]
        exact Submodule.finrank_mono
          (AffineSubspace.direction_le (affineSpan_mono ℝ hF.1.subset))
      have hFQ : F = Q := by
        by_contra hne
        have hproper : F ⊂ Q := hF.1.subset.ssubset_of_ne hne
        have hdrop :=
          finrank_direction_affineSpan_le_sub_one_of_ssubset
            hQ hF.1 (IsExposed.refl Q) hproper
        have hFdim_lower : d - 1 ≤ polyhedronDim F := hF.2
        simp only [polyhedronDim] at hFdim_lower hQdim_le hFdim_le_Q hdrop
        omega
      simp [hFQ]
    calc
      topFaces.encard ≤ ({Q} : Set (Set (Fin d → ℝ))).encard :=
        Set.encard_mono htop_subset
      _ ≤ 1 := by simp
      _ ≤ 3 := by norm_num
      _ ≤ 2 * ridges.encard + 3 := self_le_add_left 3 (2 * ridges.encard)

end MatrixPolyhedron
