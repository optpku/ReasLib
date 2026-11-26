module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import ReasLib.AlgebraicTopology.FundamentalGroup
public import ReasLib.Topology.Covering.PathConnected

public section

open CategoryTheory
open scoped FundamentalGroup

universe u

variable {E E' B : Type u}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]

namespace CategoryTheory.Over

/-- A morphism over `B` sends each point of the fiber of `p` over `b` into the fiber
of `p'` over `b`. -/
theorem topCatHom_mem_fiber {p : C(E, B)} {p' : C(E', B)} {b : B}
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p')) (e : p ⁻¹' {b}) :
    p' (h.left.hom e.1) = b := by
  have hcomm : p' (h.left.hom e.1) = p e.1 :=
    congrArg (fun f : TopCat.of E ⟶ TopCat.of B ↦ f.hom e.1) (Over.w h)
  exact hcomm.trans e.2

/-- Equal continuous maps induce equal homomorphisms on fundamental groups when the
source and target basepoints agree. -/
private theorem mapOfEq_eq_of_eq {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (hfg : f = g) {x : X} {y : Y} (hf : f x = y) (hg : g x = y) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  cases hfg
  rfl

/-- A morphism over `B` from `p` to `p'` sending the fiber point `e` to `e'` gives an
inclusion of their fundamental-group images in `π₁(B, b)`. -/
theorem fundamentalGroup_mapOfEq_range_le
    {p : C(E, B)} {p' : C(E', B)}
    (b : B) (e : p ⁻¹' {b}) (e' : p' ⁻¹' {b})
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p'))
    (hh : h.left.hom e.1 = e'.1) :
    (FundamentalGroup.mapOfEq p e.2).range ≤
      (FundamentalGroup.mapOfEq p' e'.2).range := by
  intro x hx
  rcases MonoidHom.mem_range.mp hx with ⟨γ, rfl⟩
  refine MonoidHom.mem_range.mpr ⟨(FundamentalGroup.mapOfEq h.left.hom hh) γ, ?_⟩
  have hbase : (p'.comp h.left.hom) e.1 = b :=
    (congrArg p' hh).trans e'.2
  have hcomp :
      FundamentalGroup.mapOfEq (p'.comp h.left.hom) hbase =
        (FundamentalGroup.mapOfEq p' e'.2).comp (FundamentalGroup.mapOfEq h.left.hom hh) :=
    FundamentalGroup.mapOfEq_comp h.left.hom p' hh e'.2
  have hcomm : p'.comp h.left.hom = p :=
    congrArg (fun f : TopCat.of E ⟶ TopCat.of B ↦ f.hom) (Over.w h)
  have hEq := mapOfEq_eq_of_eq hcomm hbase e.2
  exact congrArg (fun F ↦ F γ) (hcomp.symm.trans hEq)

end CategoryTheory.Over

namespace IsPathConnectedCoveringMap

/-- Restriction of a morphism over `B` between continuous projections to the fiber over `b`. -/
@[expose] def coveringSpaceHomToFiberFun {p : C(E, B)} {p' : C(E', B)} (b : B) :
    (Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p')) →
      p ⁻¹' {b} → p' ⁻¹' {b} :=
  fun h e ↦ ⟨h.left.hom e.1, Over.topCatHom_mem_fiber h e⟩

section

variable {p : C(E, B)}

/-- Restricting the identity covering-space endomorphism to a fiber
gives the identity map. -/
theorem coveringSpaceHomToFiberFun_id (b : B) :
    coveringSpaceHomToFiberFun (p := p) (p' := p) b (𝟙 (Over.mk (TopCat.ofHom p))) = id := by
  funext x
  -- The identity over-morphism acts trivially on the chosen fiber point.
  apply Subtype.ext
  rfl

/-- Restricting a composite covering-space endomorphism to a fiber
composes the induced fiber maps in the same order. -/
theorem coveringSpaceHomToFiberFun_comp (b : B)
    (h₁ h₂ : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p)) :
    coveringSpaceHomToFiberFun (p := p) (p' := p) b (h₁ ≫ h₂) =
      coveringSpaceHomToFiberFun (p := p) (p' := p) b h₂ ∘
        coveringSpaceHomToFiberFun (p := p) (p' := p) b h₁ := by
  funext x
  -- Composition in the over-category composes the underlying maps on fiber points.
  apply Subtype.ext
  rfl

end

/-- The inverse of an isomorphism over `B` sending `e` to `e'` sends `e'` back to `e`. -/
private theorem inv_left_maps_basepoint
    {p : C(E, B)} {p' : C(E', B)}
    (b : B) (e : p ⁻¹' {b}) (e' : p' ⁻¹' {b})
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p')) [iso : IsIso h]
    (hh : h.left.hom e.1 = e'.1) :
    (inv h).left.hom e'.1 = e.1 := by
  have hcomp := congrArg (fun f : TopCat.of E ⟶ TopCat.of E ↦ f.hom e.1)
    (Over.hom_left_inv_left (asIso h))
  calc
    (inv h).left.hom e'.1 = (inv h).left.hom (h.left.hom e.1) := by rw [hh]
    _ = e.1 := hcomp

variable [PathConnectedSpace E] [LocallyPathConnectedSpace E]
variable {p : C(E, B)} {p' : C(E', B)}

/-- For path-connected covering maps `p` and `p'` and points `e` and `e'` in their fibers
over `b`, there is a unique morphism of covering spaces over `B` sending `e` to `e'` if and
only if `p_*(π₁(E,e))` is contained in `p'_*(π₁(E',e'))` in `π₁(B,b)`. The source total
space `E` is assumed path connected and locally path connected. -/
theorem existsUnique_coveringSpaceMorphism_iff_fundamentalGroup_range_le
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p')
    (b : B) (e : p ⁻¹' {b}) (e' : p' ⁻¹' {b}) :
    (∃! h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p'), h.left.hom e.1 = e'.1) ↔
      (FundamentalGroup.mapOfEq p e.2).range ≤
        (FundamentalGroup.mapOfEq p' e'.2).range := by
  let _ := hp
  constructor
  · rintro ⟨h, hh, -⟩
    exact Over.fundamentalGroup_mapOfEq_range_le b e e' h hh
  · rcases e with ⟨e, he⟩
    rcases e' with ⟨e', he'⟩
    change p e = b at he
    change p' e' = b at he'
    subst b
    intro hsub
    have hcov := hp'.isCoveringMap
    have hsub' :
        (FundamentalGroup.map p e).range ≤
          (FundamentalGroup.mapOfEq ⟨p', hcov.continuous⟩ he').range := by
      change (FundamentalGroup.map p e).range ≤ (FundamentalGroup.mapOfEq p' he').range
      simpa only [FundamentalGroup.mapOfEq_rfl] using hsub
    -- The unique lift of the source projection gives the morphism over the base.
    obtain ⟨F, hF, huniq⟩ :=
      hcov.existsUnique_continuousMap_lifts_of_range_le he' hsub'
    refine ⟨Over.homMk (TopCat.ofHom F) ?_, ?_, ?_⟩
    · apply TopCat.Hom.ext
      exact ContinuousMap.ext (congrFun hF.2)
    · exact hF.1
    · intro h hh
      have hcommh : p' ∘ h.left.hom = p :=
        congrArg (fun f : TopCat.of E ⟶ TopCat.of B ↦ (f.hom : E → B)) (Over.w h)
      have hleft : h.left.hom = F := huniq h.left.hom ⟨hh, hcommh⟩
      exact Over.OverMorphism.ext (congrArg TopCat.ofHom hleft)

section ReverseDirection

variable [PathConnectedSpace E'] [LocallyPathConnectedSpace E']

/-- A point-preserving morphism between path-connected covering maps with path-connected,
locally path-connected total spaces is an isomorphism over `B` exactly when their
fundamental-group images in `π₁(B, b)` coincide. -/
theorem coveringSpaceMorphism_isIso_iff_fundamentalGroup_range_eq
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p')
    (b : B) (e : p ⁻¹' {b}) (e' : p' ⁻¹' {b})
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p'))
    (hh : h.left.hom e.1 = e'.1) :
    IsIso h ↔
      (FundamentalGroup.mapOfEq p e.2).range =
        (FundamentalGroup.mapOfEq p' e'.2).range := by
  constructor
  · intro hIso
    have hle := Over.fundamentalGroup_mapOfEq_range_le b e e' h hh
    have hhi := inv_left_maps_basepoint b e e' h (iso := hIso) hh
    have hge := Over.fundamentalGroup_mapOfEq_range_le b e' e (inv h (I := hIso)) hhi
    exact le_antisymm hle hge
  · intro hEq
    -- Equality gives a reverse morphism preserving the chosen points.
    obtain ⟨g, hg, -⟩ :=
      (existsUnique_coveringSpaceMorphism_iff_fundamentalGroup_range_le
        hp' hp b e' e).mpr hEq.ge
    have hself :
        ∃! k : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p),
          k.left.hom e.1 = e.1 :=
      (existsUnique_coveringSpaceMorphism_iff_fundamentalGroup_range_le
        hp hp b e e).mpr le_rfl
    obtain ⟨k, _, hkunique⟩ := hself
    have hhg : (h ≫ g).left.hom e.1 = e.1 := by
      change g.left.hom (h.left.hom e.1) = e.1
      rw [hh, hg]
    -- Uniqueness identifies the point-preserving composites with the identities.
    have hcomp_id : h ≫ g = 𝟙 _ :=
      (hkunique (h ≫ g) hhg).trans (hkunique (𝟙 _) rfl).symm
    have hself' :
        ∃! k : Over.mk (TopCat.ofHom p') ⟶ Over.mk (TopCat.ofHom p'),
          k.left.hom e'.1 = e'.1 :=
      (existsUnique_coveringSpaceMorphism_iff_fundamentalGroup_range_le
        hp' hp' b e' e').mpr le_rfl
    obtain ⟨k', _, hk'unique⟩ := hself'
    have hghh : (g ≫ h).left.hom e'.1 = e'.1 := by
      change h.left.hom (g.left.hom e'.1) = e'.1
      rw [hg, hh]
    have hcomp'_id : g ≫ h = 𝟙 _ :=
      (hk'unique (g ≫ h) hghh).trans (hk'unique (𝟙 _) rfl).symm
    exact IsIso.mk ⟨g, hcomp_id, hcomp'_id⟩

/-- For a morphism between path-connected covering maps with path-connected, locally
path-connected total spaces sending `e` to `e'` over `b`, the underlying map is a
homeomorphism exactly when the fundamental-group images in `π₁(B, b)` coincide. -/
theorem coveringSpaceMorphism_isHomeomorph_iff_fundamentalGroup_range_eq
    (hp : IsPathConnectedCoveringMap p) (hp' : IsPathConnectedCoveringMap p')
    (b : B) (e : p ⁻¹' {b}) (e' : p' ⁻¹' {b})
    (h : Over.mk (TopCat.ofHom p) ⟶ Over.mk (TopCat.ofHom p'))
    (hh : h.left.hom e.1 = e'.1) :
    IsHomeomorph h.left ↔
      (FundamentalGroup.mapOfEq p e.2).range =
        (FundamentalGroup.mapOfEq p' e'.2).range := by
  have hforget : IsIso h.left ↔ IsIso h :=
    isIso_iff_of_reflects_iso h (Over.forget (TopCat.of B))
  exact (TopCat.isIso_iff_isHomeomorph h.left).symm.trans <|
    hforget.trans (coveringSpaceMorphism_isIso_iff_fundamentalGroup_range_eq hp hp' b e e' h hh)

end ReverseDirection

end IsPathConnectedCoveringMap
