/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExposedFace
public import ReasLib.Analysis.Convex.RecessionCone.Topology
public import Mathlib.Geometry.Convex.Cone.Basic

/-!
# Extreme and exposed directions

A nonzero direction of a half-line face of a convex set is an extreme
direction. It is exposed when the half-line face is exposed by a linear
functional. For convex cones the corresponding rays start at the origin,
and every exposed ray is extreme.

Extreme directions of a closed convex set belong to its recession cone.
In Euclidean space, passing to the recession cone preserves extremality
and exposure of these directions. A closed convex set with trivial
recession cone has no extreme directions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 18.
-/

@[expose] public section

section

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]

/-- For a convex cone, an *extreme ray* is a face that is a half-line
emanating from the origin; equivalently, it is a face of the form `{t • x | t ≥ 0}` for some
nonzero vector `x`. -/
def IsExtremeRay (K : ConvexCone 𝕜 E) (R : Set E) : Prop :=
  IsFace (𝕜 := 𝕜) (K : Set E) R ∧ ∃ x : E, x ≠ 0 ∧ R = (fun t : 𝕜 => t • x) '' Set.Ici (0 : 𝕜)

/-- A nonzero vector `d` is a direction of the half-line `C'` if `C'` is the set of
points `x + t • d` for some base point `x` and all `t ≥ 0`. -/
def IsDirectionOf (C' : Set E) (d : E) : Prop :=
  ∃ x : E, d ≠ 0 ∧ C' = (fun t : 𝕜 => x + t • d) '' Set.Ici (0 : 𝕜)

/-- A *half-line face* of a convex set `C` is a face `C'` of `C` that
is a half-line (ray) in the ambient space. -/
def IsHalfLineFace (C C' : Set E) : Prop :=
  IsFace (𝕜 := 𝕜) C C' ∧ ∃ d : E, IsDirectionOf (𝕜 := 𝕜) C' d

/-- A vector `d` is an *extreme direction* of a convex set `C` if it
is the direction of some half-line face `C'` of `C`. -/
def IsExtremeDirection (C : Set E) (d : E) : Prop :=
  ∃ C' : Set E, IsHalfLineFace (𝕜 := 𝕜) C C' ∧ IsDirectionOf (𝕜 := 𝕜) C' d

end

section

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- A half-line face `C'` of a convex set `C` is *exposed* if
it is an exposed face of `C` (equivalently: it is the set of maximizers of some linear functional
over `C`). -/
def IsExposedHalfLineFace (C C' : Set F) : Prop :=
  IsHalfLineFace (𝕜 := ℝ) C C' ∧ IsExposedFace C C'

/-- A vector `d` is an *exposed direction* of a convex set `C` if it
is the direction of some exposed half-line face of `C`. -/
def IsExposedDirection (C : Set F) (d : F) : Prop :=
  ∃ C' : Set F, IsExposedHalfLineFace C C' ∧ IsDirectionOf (𝕜 := ℝ) C' d

/-- The *exposed directions* (exposed points at infinity) of a convex set `C` are
defined to be the directions of the exposed half-line faces of `C`. -/
def exposedDirections (C : Set F) : Set F :=
  {d : F | IsExposedDirection C d}

/-- A set `R` is an *exposed ray* of a convex cone `K` if it is an exposed
face of `K` and it is a half-line of the form `{t • x | t ≥ 0}` for some nonzero `x`. -/
def IsExposedRay (K : ConvexCone ℝ F) (R : Set F) : Prop :=
  IsExposedFace (C := (K : Set F)) R ∧
    ∃ x : F, x ≠ 0 ∧ R = (fun t : ℝ => t • x) '' Set.Ici (0 : ℝ)

/-- Every exposed ray of a convex cone is an extreme ray of that cone. -/
theorem isExtremeRay_of_isExposedRay (K : ConvexCone ℝ F) (R : Set F) (hR : IsExposedRay K R) :
    IsExtremeRay (𝕜 := ℝ) K R := by
  rcases hR with ⟨hExposed, hRay⟩
  rcases hExposed with ⟨hKconv, -, ⟨h, hRmax⟩⟩
  have hface : IsFace (𝕜 := ℝ) (K : Set F) R := by
    simpa [hRmax] using (isFace_maximizers (C := (K : Set F)) (h := h) hKconv)
  exact ⟨hface, hRay⟩

end

/-- Extreme directions of a face are extreme directions of the ambient set. -/
lemma isExtremeDirection_of_isFace {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜]
    [AddCommMonoid E] [SMul 𝕜 E] {C F : Set E} {d : E}
    (hF : IsFace (𝕜 := 𝕜) C F) (hd : IsExtremeDirection (𝕜 := 𝕜) F d) :
    IsExtremeDirection (𝕜 := 𝕜) C d := by
  rcases hd with ⟨F', hhalf, hdir⟩
  rcases hhalf with ⟨hface, hdir'⟩
  refine ⟨F', ?_, hdir⟩
  refine ⟨?_, hdir'⟩
  exact isFace_trans hF hface

/-- The nonzero direction of a convex real affine ray is an extreme direction of that ray. -/
lemma isExtremeDirection_of_eq_image_add_smul_Ici {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    {C : Set E} {x0 d : E} (hd : d ≠ 0)
    (hC : C = (fun t : ℝ => x0 + t • d) '' Set.Ici (0 : ℝ)) (hCconv : Convex ℝ C) :
    IsExtremeDirection (𝕜 := ℝ) C d := by
  refine ⟨C, ?_, ?_⟩
  · refine ⟨isFace_self (C := C) hCconv, ?_⟩
    exact ⟨d, ⟨x0, hd, hC⟩⟩
  · exact ⟨x0, hd, hC⟩

/-- Every extreme direction of a closed set in a real normed space belongs to its
recession cone. The half-line face witness gives convexity of the ambient set. -/
theorem IsExtremeDirection.mem_rayRecessionCone
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {d : E}
    (hd : IsExtremeDirection (𝕜 := ℝ) C d) (hCclosed : IsClosed C) :
    d ∈ Set.rayRecessionCone ℝ C := by
  rcases hd with ⟨C', ⟨hface, _⟩, x0, _, hC'Eq⟩
  have hray (t : ℝ) (ht : 0 ≤ t) : x0 + t • d ∈ C := by
    apply hface.2.subset
    rw [hC'Eq]
    exact ⟨t, ht, rfl⟩
  have hx0 : x0 ∈ C := by simpa using hray 0 le_rfl
  exact halfline_mem_recessionCone ⟨x0, hx0⟩ hCclosed hface.1 hray

/-- An extreme direction yields a recession direction for closed convex sets in `ℝⁿ`. -/
lemma mem_recessionCone_of_isExtremeDirection {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C) {d : EuclideanSpace ℝ (Fin n)}
    (hd : IsExtremeDirection (𝕜 := ℝ) C d) :
    d ∈ Set.rayRecessionCone ℝ C :=
  hd.mem_rayRecessionCone hCclosed

/-- An extreme direction of a closed convex Euclidean set is an extreme direction of
its recession cone. -/
theorem isExtremeDirection_recessionCone_of_isExtremeDirection {n : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n))) (hCclosed : IsClosed C)
    {d : EuclideanSpace ℝ (Fin n)} (hd : IsExtremeDirection (𝕜 := ℝ) C d) :
    IsExtremeDirection (𝕜 := ℝ) (Set.rayRecessionCone ℝ C) d := by
  rcases hd with ⟨C', hhalf, hdir⟩
  rcases hhalf with ⟨hface, _⟩
  rcases hdir with ⟨x0, hdne, hC'Eq⟩
  have hdir' : IsDirectionOf (𝕜 := ℝ) C' d := ⟨x0, hdne, hC'Eq⟩
  have hsubset : C' ⊆ C := hface.2.subset
  have hx0C' : x0 ∈ C' := by
    have : x0 + (0 : ℝ) • d ∈ (fun t : ℝ => x0 + t • d) '' Set.Ici (0 : ℝ) :=
      ⟨0, by simp, by simp⟩
    simpa [hC'Eq] using this
  have hx0C : x0 ∈ C := hsubset hx0C'
  have hconv : Convex ℝ C := hface.1
  have hhalf' : IsHalfLineFace (𝕜 := ℝ) C C' := ⟨hface, ⟨d, hdir'⟩⟩
  have hdrec : d ∈ Set.rayRecessionCone ℝ C :=
    mem_recessionCone_of_isExtremeDirection (hCclosed := hCclosed) ⟨C', hhalf', hdir'⟩
  let R : Set (EuclideanSpace ℝ (Fin n)) := (fun t : ℝ => t • d) '' Set.Ici (0 : ℝ)
  have hdirR : IsDirectionOf (𝕜 := ℝ) R d := by
    refine ⟨0, hdne, ?_⟩
    simp [R]
  refine ⟨R, ?_, hdirR⟩
  refine ⟨?_, ⟨d, hdirR⟩⟩
  refine ⟨recessionCone_convex (C := C) hconv, ?_⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases hz with ⟨t, ht, rfl⟩
    exact Set.smul_mem_rayRecessionCone hdrec ht
  · intro u hu v hv z hz hseg
    have hx0uC : x0 + u ∈ C := by
      have := Set.mem_rayRecessionCone_iff.mp hu hx0C 1 zero_le_one
      simpa using this
    have hx0vC : x0 + v ∈ C := by
      have := Set.mem_rayRecessionCone_iff.mp hv hx0C 1 zero_le_one
      simpa using this
    have hx0zC' : x0 + z ∈ C' := by
      rcases hz with ⟨t, ht, rfl⟩
      have : x0 + t • d ∈ (fun t : ℝ => x0 + t • d) '' Set.Ici (0 : ℝ) :=
        ⟨t, ht, rfl⟩
      simpa [hC'Eq] using this
    have hx0zseg :
        x0 + z ∈ openSegment ℝ (x0 + u) (x0 + v) := by
      exact
        (mem_openSegment_translate (𝕜 := ℝ) x0 (x := z) (b := u) (c := v)).2 hseg
    have hx0uC' : x0 + u ∈ C' :=
      hface.2.left_mem_of_mem_openSegment hx0uC hx0vC hx0zC' hx0zseg
    rcases (by simpa [hC'Eq] using hx0uC') with ⟨t, ht, ht_eq⟩
    exact ⟨t, ht, ht_eq⟩

/-- Exposed directions are extreme directions. -/
lemma isExtremeDirection_of_isExposedDirection {F : Type*} [AddCommGroup F] [Module ℝ F]
    {C : Set F} {d : F} (hd : IsExposedDirection C d) : IsExtremeDirection (𝕜 := ℝ) C d := by
  rcases hd with ⟨C', hhalf, hdir⟩
  exact ⟨C', hhalf.1, hdir⟩

/-- An exposed direction of a closed convex set in `ℝⁿ` is an exposed direction of its
recession cone. -/
theorem IsExposedDirection.rayRecessionCone {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCclosed : IsClosed C)
    {d : EuclideanSpace ℝ (Fin n)} (hd : IsExposedDirection C d) :
    IsExposedDirection (Set.rayRecessionCone ℝ C) d := by
  have hdrec := mem_recessionCone_of_isExtremeDirection hCclosed
    (isExtremeDirection_of_isExposedDirection hd)
  rcases hd with ⟨C', ⟨_, hCconv, _, h, hC'max⟩, x0, hdne, hC'ray⟩
  have hrayMax (t : ℝ) (ht : 0 ≤ t) : x0 + t • d ∈ maximizers C h := by
    rw [← hC'max, hC'ray]
    exact ⟨t, ht, rfl⟩
  have hx0max : x0 ∈ maximizers C h := by simpa using hrayMax 0 le_rfl
  obtain ⟨hx0C, hx0le⟩ := mem_maximizers_iff.mp hx0max
  let K := Set.rayRecessionCone ℝ C
  have hadd (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ K) : x0 + u ∈ C := by
    simpa using Set.mem_rayRecessionCone_iff.mp hu hx0C 1 zero_le_one
  have hnonpos (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ K) : h u ≤ 0 := by
    apply le_of_add_le_add_left (a := h x0)
    simpa only [map_add, add_zero] using hx0le (x0 + u) (hadd u hu)
  have hd0 : h d = 0 := by
    have hx0dmax : x0 + d ∈ maximizers C h := by simpa using hrayMax 1 zero_le_one
    apply add_left_cancel (a := h x0)
    simpa only [map_add, add_zero] using h_eq_of_mem_maximizers hx0dmax hx0max
  have hlevel : maximizers K h = K ∩ {u | h u = 0} :=
    maximizers_eq_inter_levelset_of_le_of_exists_eq hnonpos
      ⟨0, Set.zero_mem_rayRecessionCone, h.map_zero⟩
  have hmaxRay : maximizers K h = (fun t : ℝ => t • d) '' Set.Ici (0 : ℝ) := by
    rw [hlevel]
    ext u
    constructor
    · rintro ⟨hu, hu0⟩
      have hvalue : h u = 0 := hu0
      have humax : x0 + u ∈ maximizers C h :=
        mem_maximizers_of_mem_of_eq_value hx0max (hadd u hu) (by simp [hvalue])
      have huRay : x0 + u ∈ (fun t : ℝ => x0 + t • d) '' Set.Ici (0 : ℝ) := by
        rwa [← hC'max, hC'ray] at humax
      obtain ⟨t, ht, ht_eq⟩ := huRay
      exact ⟨t, ht, add_left_cancel ht_eq⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Set.smul_mem_rayRecessionCone hdrec ht, ?_⟩
      change h (t • d) = 0
      simp [hd0]
  have hconvK : Convex ℝ K := recessionCone_convex hCconv
  have hdir : IsDirectionOf (𝕜 := ℝ) (maximizers K h) d := by
    exact ⟨0, hdne, by simpa only [zero_add] using hmaxRay⟩
  have hface := isFace_maximizers K h hconvK
  exact ⟨maximizers K h, ⟨⟨hface, d, hdir⟩, hconvK, hface.2.subset, h, rfl⟩, hdir⟩

/-- A closed set whose recession cone is the singleton zero has no extreme directions. -/
lemma extremeDirections_eq_empty_of_recessionCone_eq_singleton_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hCclosed : IsClosed C) (hrec : Set.rayRecessionCone ℝ C = {0}) :
    {d : E | IsExtremeDirection (𝕜 := ℝ) C d} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  intro d hd
  have hdext : IsExtremeDirection (𝕜 := ℝ) C d := hd
  have hdrec := hdext.mem_rayRecessionCone hCclosed
  rw [hrec] at hdrec
  obtain ⟨_, _, _, hdne, _⟩ := hdext
  exact hdne (Set.mem_singleton_iff.mp hdrec)
