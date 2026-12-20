/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.IntersectionCut
public import ReasLib.Optimization.IntegerProgramming.LatticeFree.CenteredFacet
public import ReasLib.Optimization.MixedInteger.Flattening
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Intersection cuts from centered facet normals

For a lattice-free polyhedron with a specified interior point, each facet
inequality can be centered at that point and normalized to have right-hand side
one. This presentation is unique up to reindexing. For the cylinder over the
polyhedron, the cut coefficient of a ray is the maximum dot product of the facet
normals with the ray's projection onto the integer-coordinate block.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 6.2.2.
-/

public section

open scoped BigOperators Matrix

noncomputable section

variable {p : ℕ}

namespace IntersectionCut

/-- The ENNReal image of `Set.Icc 0 a` has supremum `ENNReal.ofReal a`
when `a` is nonnegative. -/
private lemma sSup_ofReal_image_Icc
    {a : ℝ}
    (ha : 0 ≤ a) :
    sSup (ENNReal.ofReal '' Set.Icc (0 : ℝ) a) = ENNReal.ofReal a := by
  -- The endpoint `a` lies in the image, and every other image point is bounded above by it.
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ENNReal.ofReal_le_ofReal ht.2
  · exact le_sSup ⟨a, ⟨ha, le_rfl⟩, rfl⟩

/-- The ENNReal image of `Set.Ici 0` is unbounded, so its supremum is
`⊤`. -/
private lemma sSup_ofReal_image_Ici :
    sSup (ENNReal.ofReal '' Set.Ici (0 : ℝ)) = (⊤ : ENNReal) := by
  -- Every finite ENNReal value is dominated by the image point at `toReal + 1`.
  rw [sSup_eq_top]
  intro b hb
  have hbtop : b ≠ ⊤ := lt_top_iff_ne_top.mp hb
  have hbReal_nonneg : 0 ≤ b.toReal := ENNReal.toReal_nonneg
  have hbReal_pos : 0 < b.toReal + 1 := by
    linarith
  refine ⟨ENNReal.ofReal (b.toReal + 1), ?_, ?_⟩
  · refine ⟨b.toReal + 1, ?_, rfl⟩
    exact add_nonneg hbReal_nonneg zero_le_one
  · have hb_eq : b = ENNReal.ofReal b.toReal := by
      symm
      exact ENNReal.ofReal_toReal hbtop
    have hlt : ENNReal.ofReal b.toReal < ENNReal.ofReal (b.toReal + 1) := by
      exact (ENNReal.ofReal_lt_ofReal_iff hbReal_pos).2 (by linarith)
    calc
      b = ENNReal.ofReal b.toReal := hb_eq
      _ < ENNReal.ofReal (b.toReal + 1) := hlt

/-- Admissible ray parameters for the cylinder over a centered facet
presentation are exactly the nonnegative parameters satisfying all centered facet inequalities on
the first block. -/
lemma mem_centeredCylinderRayParameters_iff
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {t : ℕ}
    {normals : Fin t → Fin p → ℝ}
    (hpresentation : IsCenteredFacetPresentation K xbar normals)
    {n k : ℕ}
    (xfree : Fin (n - p) → ℝ)
    (rays : Fin k → MixedRealPoint p (n - p))
    (j : Fin k)
    (a : ℝ) :
    a ∈ IntersectionCut.ray_admissible_parameters
        (Fin.appendEquiv p (n - p) '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))))
        (Fin.appendEquiv p (n - p) (xbar, xfree))
        (fun j ↦ Fin.appendEquiv p (n - p) (rays j))
        j ↔
      0 ≤ a ∧ ∀ i : Fin t, a * (normals i ⬝ᵥ (rays j).1) ≤ 1 := by
  rw [IntersectionCut.mem_ray_admissible_parameters_iff]
  have hflat :
      Fin.appendEquiv p (n - p) (xbar, xfree) +
          a • Fin.appendEquiv p (n - p) (rays j) =
        Fin.appendEquiv p (n - p)
          ((xbar, xfree) + a • rays j) := by
    simpa using (Fin.appendEquiv_add_smul (xbar, xfree) (rays j) a).symm
  constructor
  · rintro ⟨ha_nonneg, ha_mem⟩
    refine ⟨ha_nonneg, ?_⟩
    have hfirst_mem :
        xbar + a • (rays j).1 ∈ K := by
      rcases ha_mem with ⟨xy, hxy, hxy_eq⟩
      have hxy_def :
          xy = (xbar + a • (rays j).1, xfree + a • (rays j).2) := by
        apply (Fin.appendEquiv p (n - p)).injective
        exact hxy_eq.trans hflat
      simpa [hxy_def] using hxy.1
    have hxcentered :
        xbar + a • (rays j).1 ∈ centered_polyhedron_of_normals xbar normals := by
      simpa [hpresentation.eq_centered_polyhedron_of_normals] using hfirst_mem
    intro i
    have hi := hxcentered i
    simpa [centered_facet_functional_add_smul] using hi
  · rintro ⟨ha_nonneg, ha_mem⟩
    refine ⟨ha_nonneg, ?_⟩
    have hfirst_mem :
        xbar + a • (rays j).1 ∈ K := by
      have hxcentered :
          xbar + a • (rays j).1 ∈ centered_polyhedron_of_normals xbar normals := by
        intro i
        simpa [centered_facet_functional_add_smul] using ha_mem i
      simpa [hpresentation.eq_centered_polyhedron_of_normals] using hxcentered
    refine ⟨(xbar + a • (rays j).1, xfree + a • (rays j).2), ?_, ?_⟩
    · exact ⟨hfirst_mem, Set.mem_univ _⟩
    · calc
        Fin.appendEquiv p (n - p) (xbar + a • (rays j).1, xfree + a • (rays j).2)
            = Fin.appendEquiv p (n - p) ((xbar, xfree) + a • rays j) := by
                rfl
        _ = Fin.appendEquiv p (n - p) (xbar, xfree) +
              a • Fin.appendEquiv p (n - p) (rays j) := by
                exact hflat.symm

/-- The admissible ray parameters for the cylinder over a centered facet
presentation are a closed interval when the maximal slope is positive and `Set.Ici 0` otherwise. -/
lemma centeredCylinderRayParameters_eq
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {t : ℕ}
    [NeZero t]
    {normals : Fin t → Fin p → ℝ}
    (hpresentation : IsCenteredFacetPresentation K xbar normals)
    {n k : ℕ}
    (xfree : Fin (n - p) → ℝ)
    (rays : Fin k → MixedRealPoint p (n - p))
    (j : Fin k) :
    let s : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin t ↦ normals i ⬝ᵥ (rays j).1)
    IntersectionCut.ray_admissible_parameters
      (Fin.appendEquiv p (n - p) '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))))
      (Fin.appendEquiv p (n - p) (xbar, xfree))
      (fun j ↦ Fin.appendEquiv p (n - p) (rays j))
      j =
      if 0 < s then Set.Icc 0 (1 / s) else Set.Ici 0 := by
  let s : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin t ↦ normals i ⬝ᵥ (rays j).1)
  ext a
  rw [mem_centeredCylinderRayParameters_iff hpresentation xfree rays j a]
  by_cases hs : 0 < s
  · -- In the positive-slope branch, the active facet attaining the supremum supplies the endpoint.
    rw [if_pos hs, Set.mem_Icc]
    constructor
    · rintro ⟨ha_nonneg, ha_memK⟩
      refine ⟨ha_nonneg, ?_⟩
      obtain ⟨imax, -, himax⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : Fin t ↦ normals i ⬝ᵥ (rays j).1)
      have himax_le_one : a * (normals imax ⬝ᵥ (rays j).1) ≤ 1 := ha_memK imax
      have has_le_one : a * s ≤ 1 := by
        simpa [s, himax] using himax_le_one
      exact (le_div_iff₀ hs).2 (by simpa [mul_comm] using has_le_one)
    · rintro ⟨ha_nonneg, ha_bound⟩
      refine ⟨ha_nonneg, ?_⟩
      intro i
      have hsi : normals i ⬝ᵥ (rays j).1 ≤ s := by
        dsimp [s]
        exact Finset.le_sup' (fun i : Fin t ↦ normals i ⬝ᵥ (rays j).1) (Finset.mem_univ i)
      have hmul_sup : a * (normals i ⬝ᵥ (rays j).1) ≤ a * s :=
        mul_le_mul_of_nonneg_left hsi ha_nonneg
      have has_le_one : a * s ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right ha_bound hs.le
        calc
          a * s ≤ (1 / s) * s := by
            simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
          _ = 1 := by
            field_simp [hs.ne']
      exact hmul_sup.trans has_le_one
  · -- If the maximal slope is nonpositive, every nonnegative parameter remains admissible.
    have hs_nonpos : s ≤ 0 := le_of_not_gt hs
    rw [if_neg hs, Set.mem_Ici]
    constructor
    · intro h
      exact h.1
    · intro ha_nonneg
      refine ⟨ha_nonneg, ?_⟩
      intro i
      have hsi : normals i ⬝ᵥ (rays j).1 ≤ s := by
        dsimp [s]
        exact Finset.le_sup' (fun i : Fin t ↦ normals i ⬝ᵥ (rays j).1) (Finset.mem_univ i)
      have hsi_nonpos : normals i ⬝ᵥ (rays j).1 ≤ 0 := hsi.trans hs_nonpos
      have hmul_nonpos : a * (normals i ⬝ᵥ (rays j).1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha_nonneg hsi_nonpos
      linarith

/-- For a lattice-free base `K` with a normalized centered facet presentation, the
intersection cut of `K × ℝ^(n - p)` with `p ≤ n` has coefficient along `rays j` equal to
the maximum of the dot products of the facet normals with the first `p` coordinates of that ray. -/
theorem coeff_eq_sup_facet_normal_dotProduct
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    {t : ℕ}
    [ht : NeZero t]
    (normals : Fin t → Fin p → ℝ)
    (hK_lattice_free : is_lattice_free K)
    (hpresentation : IsCenteredFacetPresentation K xbar normals)
    {n k : ℕ}
    (_hpn : p ≤ n)
    (xfree : Fin (n - p) → ℝ)
    (rays : Fin k → MixedRealPoint p (n - p))
    (j : Fin k) :
    IntersectionCut.intersection_cut_coeff
      (Fin.appendEquiv p (n - p) '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))))
      (Fin.appendEquiv p (n - p) (xbar, xfree))
      (fun j ↦ Fin.appendEquiv p (n - p) (rays j))
      j =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin t ↦ normals i ⬝ᵥ (rays j).1) := by
  let s : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin t ↦ normals i ⬝ᵥ (rays j).1)
  have hparams :
      IntersectionCut.ray_admissible_parameters
        (Fin.appendEquiv p (n - p) '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))))
        (Fin.appendEquiv p (n - p) (xbar, xfree))
        (fun j ↦ Fin.appendEquiv p (n - p) (rays j))
        j =
        if 0 < s then Set.Icc 0 (1 / s) else Set.Ici 0 := by
    -- First normalize the admissible ray parameters to the one-dimensional interval formula.
      simpa [s] using centeredCylinderRayParameters_eq hpresentation xfree rays j
  rw [IntersectionCut.intersection_cut_coeff_eq_inv_ray_intersection_parameter]
  by_cases hs : 0 < s
  · -- Positive maximal slope: the ray parameter is the finite endpoint `1 / s`.
    have hendpoint_nonneg : 0 ≤ 1 / s := by
      positivity
    have hα :
        IntersectionCut.ray_intersection_parameter
          (Fin.appendEquiv p (n - p) '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))))
          (Fin.appendEquiv p (n - p) (xbar, xfree))
          (fun j ↦ Fin.appendEquiv p (n - p) (rays j))
          j =
        (ENNReal.ofReal s)⁻¹ := by
      rw [IntersectionCut.ray_intersection_parameter_def, hparams]
      rw [if_pos hs]
      simpa [one_div, ENNReal.ofReal_inv_of_pos hs] using sSup_ofReal_image_Icc hendpoint_nonneg
    calc
      ((IntersectionCut.ray_intersection_parameter
            (Fin.appendEquiv p (n - p) '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))))
            (Fin.appendEquiv p (n - p) (xbar, xfree))
            (fun j ↦ Fin.appendEquiv p (n - p) (rays j))
            j).toReal)⁻¹
          = (((ENNReal.ofReal s)⁻¹).toReal)⁻¹ := by
              rw [hα]
      _ = ((ENNReal.ofReal s).toReal⁻¹)⁻¹ := by
            simp
      _ = (s⁻¹)⁻¹ := by
            rw [ENNReal.toReal_ofReal hs.le]
      _ = s := by
            field_simp [hs.ne']
  · -- Nonpositive maximal slope: the admissible set is unbounded, so the coefficient is `0`.
    have hs_nonneg : 0 ≤ s := supFacetSlopeNonnegOfLatticeFree hK_lattice_free hpresentation
      (rays j).1
    have hs_zero : s = 0 := le_antisymm (le_of_not_gt hs) hs_nonneg
    have hα :
        IntersectionCut.ray_intersection_parameter
          (Fin.appendEquiv p (n - p) '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))))
          (Fin.appendEquiv p (n - p) (xbar, xfree))
          (fun j ↦ Fin.appendEquiv p (n - p) (rays j))
          j =
        ⊤ := by
      rw [IntersectionCut.ray_intersection_parameter_def, hparams]
      rw [if_neg hs]
      simpa using sSup_ofReal_image_Ici
    calc
      ((IntersectionCut.ray_intersection_parameter
            (Fin.appendEquiv p (n - p) '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))))
            (Fin.appendEquiv p (n - p) (xbar, xfree))
            (fun j ↦ Fin.appendEquiv p (n - p) (rays j))
            j).toReal)⁻¹
          = ((⊤ : ENNReal).toReal)⁻¹ := by
              rw [hα]
      _ = 0 := by
            simp
      _ = s := by
            simp [hs_zero]

/-- Let `K ⊆ ℝ^p` be a `ℤ^p`-free polyhedron containing `xbar` in its interior.
Then `K` can be written uniquely in normalized centered facet form
`K = {x | ∑ h, d_h^i * (x_h - xbar_h) ≤ 1 for all i}`, and for the intersection cut of the
cylinder `K × ℝ^(n - p)` in any ambient dimension `n` with `p ≤ n`, the coefficient along each
ray is the maximum of the dot products of its first block with the facet normals. -/
theorem exists_centered_facets_and_coeff_eq_sup
    {K : Set (Fin p → ℝ)}
    {xbar : Fin p → ℝ}
    (hK_polyhedron : is_polyhedron K)
    (hK_lattice_free : is_lattice_free K)
    (hxbar_mem : xbar ∈ interior K) :
    ∃ t : ℕ, ∃ _ : NeZero t, ∃ normals : Fin t → Fin p → ℝ,
      IsCenteredFacetPresentation K xbar normals ∧
        (∀ t' : ℕ, ∀ _ : NeZero t', ∀ normals' : Fin t' → Fin p → ℝ,
          IsCenteredFacetPresentation K xbar normals' →
            ∃ e : Fin t ≃ Fin t', ∀ i : Fin t, normals' (e i) = normals i) ∧
        ∀ {n k : ℕ}, ∀ hpn : p ≤ n, ∀ xfree : Fin (n - p) → ℝ,
          ∀ rays : Fin k → MixedRealPoint p (n - p), ∀ j : Fin k,
          IntersectionCut.intersection_cut_coeff
            (Fin.appendEquiv p (n - p) '' (K ×ˢ (Set.univ : Set (Fin (n - p) → ℝ))))
            (Fin.appendEquiv p (n - p) (xbar, xfree))
            (fun j ↦ Fin.appendEquiv p (n - p) (rays j))
            j =
            Finset.univ.sup' Finset.univ_nonempty
              (fun i : Fin t ↦ normals i ⬝ᵥ (rays j).1) := by
  rcases
      exists_unique_centered_facet_presentation_up_to_reindexing
        hK_polyhedron hK_lattice_free hxbar_mem with
    ⟨t, ht, normals, hpresentation, hunique⟩
  refine ⟨t, ht, normals, hpresentation, hunique, ?_⟩
  intro n k hpn xfree rays j
  simpa using
    coeff_eq_sup_facet_normal_dotProduct
      (ht := ht)
      (K := K)
      (xbar := xbar)
      (normals := normals)
      hK_lattice_free
      hpresentation
      hpn
      xfree
      rays
      j

end IntersectionCut
