/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import ReasLib.Analysis.Convex.Face
import ReasLib.Analysis.Convex.Segment

/-!
# Exposed faces and points

The maximizers of a real linear functional on a convex set form a face.
A nonempty proper exposed face is the intersection of the set with a
supporting hyperplane, and an exposed singleton is an extreme point.

A nonempty exposed face stays exposed on any smaller convex set containing
it. The module also proves that preimages under continuous linear maps
preserve exposure by composing the exposing functional with the map.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 18.
* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli,
  *Integer Programming* (2014), Section 3.12.
-/

/-- The preimage of an exposed subset under a continuous linear map is exposed in the
preimage of the ambient set. If the exposed preimage is nonempty, composing an exposing
functional with the map gives a functional with exactly that preimage as its maximizers. -/
public theorem IsExposed.preimage_continuousLinearMap
    {𝕜 E F : Type*} [TopologicalSpace 𝕜] [Semiring 𝕜] [Preorder 𝕜]
    [AddCommMonoid E] [TopologicalSpace E] [Module 𝕜 E]
    [AddCommMonoid F] [TopologicalSpace F] [Module 𝕜 F]
    {A B : Set F} (h : IsExposed 𝕜 A B) (f : E →L[𝕜] F) :
    IsExposed 𝕜 (f ⁻¹' A) (f ⁻¹' B) := by
  rintro ⟨w, hw⟩
  obtain ⟨l, hB⟩ := h ⟨f w, hw⟩
  change f w ∈ B at hw
  rw [hB] at hw
  refine ⟨l.comp f, ?_⟩
  rw [hB]
  ext x
  change (f x ∈ A ∧ ∀ y ∈ A, l y ≤ l (f x)) ↔
    (f x ∈ A ∧ ∀ y : E, f y ∈ A → l (f y) ≤ l (f x))
  constructor
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy ↦ hmax (f y) hy⟩
  · rintro ⟨hx, hmax⟩
    exact ⟨hx, fun y hy ↦ (hw.2 y hy).trans (hmax w hw.1)⟩

@[expose] public section

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- The maximizers of a real linear functional `h` on `C` are the points of `C` where `h`
attains its maximum over `C`. -/
def maximizers (C : Set F) (h : F →ₗ[ℝ] ℝ) : Set F :=
  {x : F | x ∈ C ∧ IsMaxOn (fun x => h x) C x}

/-- Membership in the set of maximizers amounts to being in `C` and maximizing `h` on `C`. -/
lemma mem_maximizers_iff {C : Set F} {h : F →ₗ[ℝ] ℝ} {x : F} :
    x ∈ maximizers C h ↔ x ∈ C ∧ ∀ y ∈ C, h y ≤ h x := by
  constructor
  · intro hx
    rcases hx with ⟨hxC, hxmax⟩
    exact ⟨hxC, (isMaxOn_iff).1 hxmax⟩
  · intro hx
    rcases hx with ⟨hxC, hxmax⟩
    exact ⟨hxC, (isMaxOn_iff).2 hxmax⟩

/-- Any two maximizers have the same objective value. -/
lemma h_eq_of_mem_maximizers {C : Set F} {h : F →ₗ[ℝ] ℝ} {x y : F}
    (hx : x ∈ maximizers C h) (hy : y ∈ maximizers C h) :
    h x = h y := by
  rcases (mem_maximizers_iff (x := x)).1 hx with ⟨hxC, hxmax⟩
  rcases (mem_maximizers_iff (x := y)).1 hy with ⟨hyC, hymax⟩
  exact le_antisymm (hymax x hxC) (hxmax y hyC)

/-- A point in `C` with the same value as a maximizer is itself a maximizer. -/
lemma mem_maximizers_of_mem_of_eq_value {C : Set F} {h : F →ₗ[ℝ] ℝ} {x x' : F}
    (hx : x ∈ maximizers C h) (hx'C : x' ∈ C) (hxeq : h x' = h x) :
    x' ∈ maximizers C h := by
  rcases (mem_maximizers_iff (x := x)).1 hx with ⟨_, hxmax⟩
  refine (mem_maximizers_iff (x := x')).2 ?_
  refine ⟨hx'C, ?_⟩
  intro y hyC
  simpa [hxeq] using (hxmax y hyC)

/-- A real linear functional has the same value on an affine combination of two maximizers
as on either maximizer. -/
lemma h_convexCombo_eq_max {C : Set F} {h : F →ₗ[ℝ] ℝ} {x y : F} {a b : ℝ}
    (hx : x ∈ maximizers C h) (hy : y ∈ maximizers C h) (hab : a + b = 1) :
    h (a • x + b • y) = h x := by
  have hxhy : h x = h y := h_eq_of_mem_maximizers (x := x) (y := y) hx hy
  calc
    h (a • x + b • y) = h (a • x) + h (b • y) := by
      simp
    _ = a • h x + b • h y := by
      rw [h.map_smul, h.map_smul]
    _ = a • h x + b • h x := by simp [hxhy]
    _ = (a + b) • h x := by
      rw [← add_smul]
    _ = h x := by
      simp [hab]

/-- the set of maximizers of a linear
functional on a convex set is convex. -/
theorem convex_maximizers (C : Set F) (h : F →ₗ[ℝ] ℝ) (hC : Convex ℝ C) :
    Convex ℝ (maximizers C h) := by
  intro x hx y hy a b ha hb hab
  have hxC : x ∈ C := (mem_maximizers_iff (x := x)).1 hx |>.1
  have hyC : y ∈ C := (mem_maximizers_iff (x := y)).1 hy |>.1
  have hxyC : a • x + b • y ∈ C := hC hxC hyC ha hb hab
  have hxy : h (a • x + b • y) = h x :=
    h_convexCombo_eq_max (C := C) (h := h) (x := x) (y := y) (a := a) (b := b) hx hy hab
  exact mem_maximizers_of_mem_of_eq_value (C := C) (h := h) (x := x)
    (x' := a • x + b • y) hx hxyC hxy

/-- A maximizer inside an open segment forces equal endpoint values. -/
lemma h_eq_endpoints_of_mem_openSegment_of_mem_maximizers {C : Set F} {h : F →ₗ[ℝ] ℝ}
    {x y z : F} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ openSegment ℝ x y)
    (hzmax : z ∈ maximizers C h) :
    h x = h z ∧ h y = h z := by
  rcases mem_openSegment_iff_pos_coefficients.mp hz with ⟨a, b, ha, hb, hab, rfl⟩
  rcases (mem_maximizers_iff (x := a • x + b • y)).1 hzmax with ⟨_, hzmax⟩
  have hx_le : h x ≤ h (a • x + b • y) := hzmax x hx
  have hy_le : h y ≤ h (a • x + b • y) := hzmax y hy
  have hz_eq : h (a • x + b • y) = a • h x + b • h y := by
    simp
  have hz_right :
      a • h (a • x + b • y) + b • h (a • x + b • y) = h (a • x + b • y) := by
    calc
      a • h (a • x + b • y) + b • h (a • x + b • y)
          = (a + b) • h (a • x + b • y) := by
              simpa using (add_smul a b (h (a • x + b • y))).symm
      _ = h (a • x + b • y) := by
              simp [hab]
  have hx_eq : h x = h (a • x + b • y) := by
    by_contra hne
    have hx_lt : h x < h (a • x + b • y) := lt_of_le_of_ne hx_le hne
    have h1 : a • h x < a • h (a • x + b • y) := by
      have h1' : a * h x < a * h (a • x + b • y) :=
        mul_lt_mul_of_pos_left hx_lt ha
      simpa [smul_eq_mul] using h1'
    have h2 : b • h y ≤ b • h (a • x + b • y) := by
      have h2' : b * h y ≤ b * h (a • x + b • y) :=
        mul_le_mul_of_nonneg_left hy_le (le_of_lt hb)
      simpa [smul_eq_mul] using h2'
    have hlt :
        a • h x + b • h y < a • h (a • x + b • y) + b • h (a • x + b • y) :=
      add_lt_add_of_lt_of_le h1 h2
    have hlt' : a • h x + b • h y < h (a • x + b • y) := by
      calc
        a • h x + b • h y
            < a • h (a • x + b • y) + b • h (a • x + b • y) := hlt
        _ = h (a • x + b • y) := hz_right
    have : h (a • x + b • y) < h (a • x + b • y) := by
      calc
        h (a • x + b • y) = a • h x + b • h y := hz_eq
        _ < h (a • x + b • y) := hlt'
    exact (lt_irrefl _ this)
  have hy_eq : h y = h (a • x + b • y) := by
    by_contra hne
    have hy_lt : h y < h (a • x + b • y) := lt_of_le_of_ne hy_le hne
    have h1 : b • h y < b • h (a • x + b • y) := by
      have h1' : b * h y < b * h (a • x + b • y) :=
        mul_lt_mul_of_pos_left hy_lt hb
      simpa [smul_eq_mul] using h1'
    have h2 : a • h x ≤ a • h (a • x + b • y) := by
      have h2' : a * h x ≤ a * h (a • x + b • y) :=
        mul_le_mul_of_nonneg_left hx_le (le_of_lt ha)
      simpa [smul_eq_mul] using h2'
    have hlt :
        a • h x + b • h y < a • h (a • x + b • y) + b • h (a • x + b • y) :=
      add_lt_add_of_le_of_lt h2 h1
    have hlt' : a • h x + b • h y < h (a • x + b • y) := by
      calc
        a • h x + b • h y
            < a • h (a • x + b • y) + b • h (a • x + b • y) := hlt
        _ = h (a • x + b • y) := hz_right
    have : h (a • x + b • y) < h (a • x + b • y) := by
      calc
        h (a • x + b • y) = a • h x + b • h y := hz_eq
        _ < h (a • x + b • y) := hlt'
    exact (lt_irrefl _ this)
  exact ⟨hx_eq, hy_eq⟩

/-- Endpoints of an open segment containing a maximizer are maximizers. -/
lemma mem_maximizers_endpoints_of_mem_openSegment {C : Set F} {h : F →ₗ[ℝ] ℝ}
    {x y z : F} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ openSegment ℝ x y)
    (hzmax : z ∈ maximizers C h) :
    x ∈ maximizers C h ∧ y ∈ maximizers C h := by
  rcases h_eq_endpoints_of_mem_openSegment_of_mem_maximizers (hx := hx) (hy := hy)
      (hz := hz) (hzmax := hzmax) with ⟨hxz, hyz⟩
  rcases (mem_maximizers_iff (x := z)).1 hzmax with ⟨_, hzmax_le⟩
  have hxmax : x ∈ maximizers C h := by
    refine (mem_maximizers_iff (x := x)).2 ?_
    refine ⟨hx, ?_⟩
    intro w hwC
    have hwle : h w ≤ h z := hzmax_le w hwC
    simpa [hxz] using hwle
  have hymax : y ∈ maximizers C h := by
    refine (mem_maximizers_iff (x := y)).2 ?_
    refine ⟨hy, ?_⟩
    intro w hwC
    have hwle : h w ≤ h z := hzmax_le w hwC
    simpa [hyz] using hwle
  exact ⟨hxmax, hymax⟩

/-- if a maximizer lies in the relative interior
of a line segment in `C`, then every point of that segment is a maximizer. -/
theorem segment_subset_maximizers_of_mem_openSegment (C : Set F) (h : F →ₗ[ℝ] ℝ) (hC : Convex ℝ C)
    {x y z : F} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ openSegment ℝ x y)
    (hzmax : z ∈ maximizers C h) :
    segment ℝ x y ⊆ maximizers C h := by
  rcases mem_maximizers_endpoints_of_mem_openSegment (hx := hx) (hy := hy) (hz := hz)
      (hzmax := hzmax) with ⟨hxmax, hymax⟩
  exact (convex_maximizers C h hC).segment_subset hxmax hymax

/-- The set where a real linear functional attains its maximum over a convex set `C`
is a face of `C`, including when the maximizing set is empty. -/
theorem isFace_maximizers (C : Set F) (h : F →ₗ[ℝ] ℝ) (hC : Convex ℝ C) :
    IsFace (𝕜 := ℝ) C (maximizers C h) := by
  refine ⟨hC, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    exact hx.1
  · intro x hx y hy z hzmax hzseg
    rcases mem_maximizers_endpoints_of_mem_openSegment (hx := hx) (hy := hy) (hz := hzseg)
        (hzmax := hzmax) with ⟨hxmax, _⟩
    exact hxmax

/-- An algebraically exposed face of a convex set `C` is a subset of `C` equal to
the set of maximizers of some real linear functional on `C`. The functional may be zero,
and the maximizing set may be empty. -/
def IsExposedFace (C Face : Set F) : Prop :=
  Convex ℝ C ∧ Face ⊆ C ∧ ∃ h : F →ₗ[ℝ] ℝ, Face = maximizers C h

/-- Maximizers with an attained upper bound are exactly a level set. -/
lemma maximizers_eq_inter_levelset_of_le_of_exists_eq {C : Set F} {h : F →ₗ[ℝ] ℝ} {a : ℝ}
    (hle : ∀ x ∈ C, h x ≤ a) (hex : ∃ x ∈ C, h x = a) :
    maximizers C h = C ∩ {x : F | h x = a} := by
  ext x
  constructor
  · intro hx
    rcases (mem_maximizers_iff (x := x)).1 hx with ⟨hxC, hxmax⟩
    refine ⟨hxC, ?_⟩
    have hxle : h x ≤ a := hle x hxC
    rcases hex with ⟨x0, hx0C, hx0eq⟩
    have hxae : a ≤ h x := by
      have h0le : h x0 ≤ h x := hxmax x0 hx0C
      simpa [hx0eq] using h0le
    exact le_antisymm hxle hxae
  · intro hx
    rcases hx with ⟨hxC, hxeq⟩
    have hxeq' : h x = a := by simpa using hxeq
    refine (mem_maximizers_iff (x := x)).2 ?_
    refine ⟨hxC, ?_⟩
    intro y hyC
    have hyle : h y ≤ a := hle y hyC
    simpa [hxeq'] using hyle

/-- Maximizers of the zero functional are the whole set. -/
lemma maximizers_zero_eq (C : Set F) :
    maximizers C (0 : F →ₗ[ℝ] ℝ) = C := by
  ext x
  constructor
  · intro hx
    rcases (mem_maximizers_iff (x := x)).1 hx with ⟨hxC, _⟩
    exact hxC
  · intro hxC
    refine (mem_maximizers_iff (x := x)).2 ?_
    refine ⟨hxC, ?_⟩
    intro y hyC
    simp

/-- Let `C` be a convex set. A nonempty proper subset `Face ⊂ C` is an exposed face of
`C` if and only if there exists a nontrivial supporting hyperplane `H` to `C` such that
`Face = C ∩ H`. -/
theorem isExposedFace_iff_exists_supportingHyperplane (C Face : Set F)
    (hC : Convex ℝ C) (hFace_nonempty : Face.Nonempty) (hFace_proper : Face ⊂ C) :
    IsExposedFace (C := C) Face ↔
      ∃ (h : F →ₗ[ℝ] ℝ) (a : ℝ),
        h ≠ 0 ∧ (∀ x ∈ C, h x ≤ a) ∧ (∃ x ∈ C, h x = a) ∧ Face = C ∩ {x : F | h x = a} := by
  constructor
  · intro hExposed
    rcases hExposed with ⟨_, hFace_sub, ⟨h, hFace_eq⟩⟩
    rcases hFace_nonempty with ⟨x0, hx0Face⟩
    have hx0C : x0 ∈ C := hFace_sub hx0Face
    have hx0max : x0 ∈ maximizers C h := by
      simpa [hFace_eq] using hx0Face
    rcases (mem_maximizers_iff (x := x0)).1 hx0max with ⟨_, hx0max_le⟩
    let a : ℝ := h x0
    have hle : ∀ x ∈ C, h x ≤ a := by
      intro x hxC
      have := hx0max_le x hxC
      simpa [a] using this
    have hex : ∃ x ∈ C, h x = a := by
      refine ⟨x0, hx0C, ?_⟩
      simp [a]
    have hneq : h ≠ 0 := by
      intro hzero
      have hmax_eq : maximizers C h = C := by
        simpa [hzero] using (maximizers_zero_eq (C := C))
      have hFace_eqC : Face = C := by
        simp [hFace_eq, hmax_eq]
      have hFace_ne : Face ≠ C := by
        intro hEq
        apply hFace_proper.2
        intro x hx
        exact hEq.symm ▸ hx
      exact hFace_ne hFace_eqC
    have hFace_eq' : Face = C ∩ {x : F | h x = a} := by
      have hmax_eq' : maximizers C h = C ∩ {x : F | h x = a} :=
        maximizers_eq_inter_levelset_of_le_of_exists_eq (h := h) (a := a) hle hex
      simpa [hFace_eq] using hmax_eq'
    exact ⟨h, a, hneq, hle, hex, hFace_eq'⟩
  · rintro ⟨h, a, _hneq, hle, hex, hFace_eq⟩
    refine ⟨hC, ?_, ?_⟩
    · intro x hxFace
      have hx : x ∈ C ∩ {x : F | h x = a} := by
        simpa [hFace_eq] using hxFace
      exact hx.1
    · refine ⟨h, ?_⟩
      have hmax_eq : maximizers C h = C ∩ {x : F | h x = a} :=
        maximizers_eq_inter_levelset_of_le_of_exists_eq (h := h) (a := a) hle hex
      calc
        Face = C ∩ {x : F | h x = a} := hFace_eq
        _ = maximizers C h := by
          symm
          exact hmax_eq

/-- A point `x ∈ C` is an *exposed point* of a convex set `C` if the
singleton face `{x}` is an exposed face of `C` (i.e. `{x}` is the set of maximizers of some linear
functional on `C`). -/
def IsExposedPoint (C : Set F) (x : F) : Prop :=
  IsExposedFace C ({x} : Set F)

/-- Let `C` be a convex set. If `x ∈ C` is an exposed point, then `x` is an extreme
point of `C`. -/
theorem isExtremePoint_of_isExposedPoint (C : Set F) {x : F} (hx : IsExposedPoint C x) :
    IsExtremePoint (𝕜 := ℝ) C x := by
  dsimp [IsExposedPoint, IsExposedFace] at hx
  rcases hx with ⟨hC, -, ⟨h, hxEq⟩⟩
  have hface : IsFace (𝕜 := ℝ) C ({x} : Set F) := by
    simpa [hxEq.symm] using (isFace_maximizers C h hC)
  have hxext :
      Convex ℝ C ∧ IsExtremePoint (𝕜 := ℝ) C x :=
    (isFace_singleton_iff_isExtremePoint (𝕜 := ℝ) (C := C) (x := x)).1 hface
  exact hxext.2

/-- If `D ⊆ C` contains all maximizers of `h` on `C`, then the maximizers on `D` are exactly the
maximizers on `C`, provided the maximizers on `C` are nonempty. -/
lemma maximizers_eq_inter_of_subset_of_nonempty {C D : Set F} (h : F →ₗ[ℝ] ℝ) (hDC : D ⊆ C)
    (hmax : maximizers C h ⊆ D) (hnonempty : (maximizers C h).Nonempty) :
    maximizers D h = maximizers C h ∩ D := by
  ext x; constructor
  · intro hx
    rcases hnonempty with ⟨x0, hx0⟩
    rcases hx with ⟨hxD, hxmaxD⟩
    have hx0D : x0 ∈ D := hmax hx0
    have hx0_max : ∀ y ∈ C, h y ≤ h x0 := (isMaxOn_iff).1 hx0.2
    have hx_max : ∀ y ∈ D, h y ≤ h x := (isMaxOn_iff).1 hxmaxD
    have hx0_le_x : h x0 ≤ h x := hx_max x0 hx0D
    have hxC : ∀ y ∈ C, h y ≤ h x := by
      intro y hyC
      exact le_trans (hx0_max y hyC) hx0_le_x
    have hxC' : IsMaxOn (fun x => h x) C x := (isMaxOn_iff).2 hxC
    have hxCmem : x ∈ C := hDC hxD
    exact ⟨⟨hxCmem, hxC'⟩, hxD⟩
  · intro hx
    rcases hx with ⟨hxC, hxD⟩
    have hxmaxD : IsMaxOn (fun x => h x) D x := IsMaxOn.of_subset hxC.2 hDC
    exact ⟨hxD, hxmaxD⟩

/-- If `C'` is exposed in `C`, and `D` is a convex set satisfying `C' ⊆ D ⊆ C`, then
`C'` is also exposed in `D` (assuming `C'` is nonempty). -/
theorem isExposedFace_of_isExposedFace_of_subset {C C' D : Set F}
    (hC' : IsExposedFace (C := C) C') (hC'nonempty : C'.Nonempty) (hD : Convex ℝ D) (hC'D : C' ⊆ D)
    (hDC : D ⊆ C) :
    IsExposedFace (C := D) C' := by
  rcases hC' with ⟨_, _, ⟨h, hC'Eq⟩⟩
  refine ⟨hD, hC'D, ?_⟩
  refine ⟨h, ?_⟩
  have hmax : maximizers C h ⊆ D := by
    intro x hx
    have hx' : x ∈ C' := by
      simpa [hC'Eq] using hx
    exact hC'D hx'
  have hnonempty : (maximizers C h).Nonempty := by
    rcases hC'nonempty with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    simpa [hC'Eq] using hx
  have hEq : maximizers D h = maximizers C h ∩ D :=
    maximizers_eq_inter_of_subset_of_nonempty (h := h) hDC hmax hnonempty
  calc
    C' = maximizers C h := hC'Eq
    _ = maximizers C h ∩ D := by
      symm
      exact Set.inter_eq_left.mpr hmax
    _ = maximizers D h := by
      symm
      exact hEq
