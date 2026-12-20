/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Qiming Dai, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.LinearImage
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import ReasLib.Analysis.Convex.PositiveHomogeneous
public import Mathlib.Topology.MetricSpace.Bounded
import ReasLib.Analysis.Convex.EuclideanEpigraph.LinearImage
import ReasLib.Analysis.Convex.RecessionCone.LinearImage
import ReasLib.Analysis.Convex.RecessionCone.Topology
import ReasLib.Analysis.Convex.AsymptoticCone
import ReasLib.Analysis.Convex.Sublinear.EReal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Recession functions of infimal linear images

Taking the infimum of a closed proper convex function on each fiber of a
linear map gives a closed proper convex function under a recession
condition on the kernel. The kernel must exclude directions with
nonpositive forward recession value and positive reverse recession value.
Under this condition every finite fiber infimum is attained and the new
recession profile is obtained by the same infimum over fibers. The module
also gives criteria based on strict positivity of the recession profile
or boundedness of the effective domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 9.
-/

public section

open scoped Pointwise

/-- Membership in the kernel of `linearMap_prod` is componentwise. -/
private lemma mem_ker_linearMap_prod_iff {n m : Nat}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real)) (p : (Fin n → Real) × Real) :
    p ∈ LinearMap.ker (linearMap_prod A) ↔ A p.1 = 0 ∧ p.2 = 0 := by
  constructor
  · intro hp
    have hmap : linearMap_prod A p = 0 := by
      simpa using hp
    have hmap1 : A p.1 = 0 := by
      have h := congrArg Prod.fst hmap
      simpa [linearMap_prod] using h
    have hmap2 : p.2 = 0 := by
      have h := congrArg Prod.snd hmap
      simpa [linearMap_prod] using h
    exact ⟨hmap1, hmap2⟩
  · rintro ⟨h1, h2⟩
    have hmap : linearMap_prod A p = 0 := by
      ext <;> simp [linearMap_prod, h1, h2]
    simpa using hmap

/-- The recession cone of the embedded epigraph is the embedded epigraph of `h0_plus`. -/
private lemma recessionCone_embedded_epigraph_eq_epigraph_h0_plus {n : Nat}
    {h h0_plus : (Fin n → Real) → EReal}
    (hrec :
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) h) =
        epigraph (Set.univ : Set (Fin n → Real)) h0_plus) :
    Set.rayRecessionCone ℝ
        ((prodLinearEquiv_append (n := n)) ''
          epigraph (Set.univ : Set (Fin n → Real)) h) =
      (prodLinearEquiv_append (n := n)) ''
        epigraph (Set.univ : Set (Fin n → Real)) h0_plus := by
  calc
    Set.rayRecessionCone ℝ
        ((prodLinearEquiv_append (n := n)) ''
          epigraph (Set.univ : Set (Fin n → Real)) h) =
        (prodLinearEquiv_append (n := n)) ''
          Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) h) := by
      exact
        (Set.rayRecessionCone_image_linearEquiv (e := prodLinearEquiv_append (n := n))
          (C := epigraph (Set.univ : Set (Fin n → Real)) h))
    _ =
        (prodLinearEquiv_append (n := n)) ''
          epigraph (Set.univ : Set (Fin n → Real)) h0_plus := by
      simp [hrec]

/-- If the linear map separates recession directions with nonpositive forward value and
positive backward value from its kernel, every kernel recession direction of the embedded
epigraph is a lineality direction. -/
private lemma lineality_of_kernel_recession_embedded_epigraph {n m : Nat}
    {h h0_plus : (Fin n → Real) → EReal}
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hrec :
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) h) =
        epigraph (Set.univ : Set (Fin n → Real)) h0_plus)
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hA :
      ∀ z : Fin n → Real,
        h0_plus z ≤ (0 : EReal) → h0_plus (-z) > (0 : EReal) → A z ≠ 0) :
    ∀ z, z ≠ 0 →
      z ∈ Set.rayRecessionCone ℝ
        (closure ((prodLinearEquiv_append (n := n)) ''
          epigraph (Set.univ : Set (Fin n → Real)) h)) →
      (linearMap_prod_embedded (A := A)) z = 0 →
      z ∈ Set.linealitySpace
        (closure ((prodLinearEquiv_append (n := n)) ''
          epigraph (Set.univ : Set (Fin n → Real)) h)) := by
  classical
  let eN := prodLinearEquiv_append (n := n)
  let eM := prodLinearEquiv_append (n := m)
  let C : Set (EuclideanSpace Real (Fin (n + 1))) :=
    eN '' epigraph (Set.univ : Set (Fin n → Real)) h
  let Aemb := linearMap_prod_embedded (A := A)
  intro z _ hzrec hAz
  have hclosed_epi : IsClosed (epigraph Set.univ h) := by
    have hiff := lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph h
    exact hiff.2.mp (hiff.1.mp hclosed.2)
  have hCclosed : IsClosed C := by
    let home := (AffineEquiv.toContinuousAffineEquiv eN.toAffineEquiv).toHomeomorph
    exact (home.isClosed_image (s := epigraph Set.univ h)).2 hclosed_epi
  have hzrec' : z ∈ Set.rayRecessionCone ℝ C := by
    simpa [hCclosed.closure_eq, C] using hzrec
  have hrec_eq :
      Set.rayRecessionCone ℝ C =
        (prodLinearEquiv_append (n := n)) ''
          epigraph (Set.univ : Set (Fin n → Real)) h0_plus := by
    simpa [C, eN] using
      (recessionCone_embedded_epigraph_eq_epigraph_h0_plus (h := h) (h0_plus := h0_plus) hrec)
  have hzmem :
      z ∈ (prodLinearEquiv_append (n := n)) ''
        epigraph (Set.univ : Set (Fin n → Real)) h0_plus := by
    simpa [hrec_eq] using hzrec'
  rcases hzmem with ⟨p, hp, rfl⟩
  rcases p with ⟨v, μ⟩
  have hle : h0_plus v ≤ (μ : EReal) :=
    (mem_epigraph_univ_iff (f := h0_plus)).1 hp
  have hker : linearMap_prod A (v, μ) = 0 := by
    have h := congrArg (fun w => (prodLinearEquiv_append (n := m)).symm w) hAz
    simpa [Aemb, linearMap_prod_embedded_apply_append, eN, eM] using h
  have hker' : (v, μ) ∈ LinearMap.ker (linearMap_prod A) := by
    simpa using hker
  rcases (mem_ker_linearMap_prod_iff (A := A) (p := (v, μ))).1 hker' with ⟨hAv, hμ⟩
  change μ = 0 at hμ
  have hle0 : h0_plus v ≤ (0 : EReal) := by
    simpa [hμ] using hle
  have hneg : h0_plus (-v) ≤ (0 : EReal) := by
    by_contra hneg
    have hneg' : h0_plus (-v) > (0 : EReal) := lt_of_not_ge hneg
    exact (hA v hle0 hneg') hAv
  have hnegmem :
      -(prodLinearEquiv_append (n := n)) (v, μ) ∈
        (prodLinearEquiv_append (n := n)) ''
          epigraph (Set.univ : Set (Fin n → Real)) h0_plus := by
    refine ⟨(-v, -μ), ?_, ?_⟩
    · have hle' : h0_plus (-v) ≤ ((-μ) : EReal) := by
        simpa [hμ] using hneg
      exact (mem_epigraph_univ_iff (f := h0_plus)).2 hle'
    · simpa using
        (LinearMap.map_neg (prodLinearEquiv_append (n := n)).toLinearMap (v, μ))
  have hzneg' :
      -(prodLinearEquiv_append (n := n)) (v, μ) ∈ Set.rayRecessionCone ℝ C := by
    simpa [hrec_eq] using hnegmem
  have hzneg :
      -(prodLinearEquiv_append (n := n)) (v, μ) ∈
        Set.rayRecessionCone ℝ (closure C) := by
    simpa [hCclosed.closure_eq] using hzneg'
  have hzneg_mem :
      (prodLinearEquiv_append (n := n)) (v, μ) ∈
        -Set.rayRecessionCone ℝ (closure C) := by
    simpa using hzneg
  exact ⟨hzneg_mem, hzrec⟩

/-- Projecting a closed proper convex epigraph under the kernel-lineality condition gives
a closed epigraph image whose recession cone is the projected recession epigraph. -/
private lemma closed_image_epigraph_and_recession
    {n m : Nat} {h h0_plus : (Fin n → Real) → EReal}
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) h)
    (hrec :
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) h) =
        epigraph (Set.univ : Set (Fin n → Real)) h0_plus)
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hA :
      ∀ z : Fin n → Real,
        h0_plus z ≤ (0 : EReal) → h0_plus (-z) > (0 : EReal) → A z ≠ 0) :
    IsClosed (linearMap_prod A '' epigraph Set.univ h) ∧
      Set.rayRecessionCone ℝ (linearMap_prod A '' epigraph Set.univ h) =
        linearMap_prod A '' epigraph Set.univ h0_plus := by
  let eN := prodLinearEquiv_append (n := n)
  let eM := prodLinearEquiv_append (n := m)
  let C : Set (EuclideanSpace Real (Fin (n + 1))) :=
    eN '' epigraph (Set.univ : Set (Fin n → Real)) h
  let Aemb := linearMap_prod_embedded (A := A)
  have hCne : Set.Nonempty C := by
    rcases hproper.2.1 with ⟨p, hp⟩
    exact ⟨eN p, ⟨p, hp, rfl⟩⟩
  have hconv_epi :
      Convex Real (epigraph (Set.univ : Set (Fin n → Real)) h) :=
    convex_epigraph_of_convexFunctionOn (hf := hproper.1)
  have hCconv : Convex Real C := by
    simpa [C] using hconv_epi.linear_image eN.toLinearMap
  have hclosed_epi : IsClosed (epigraph Set.univ h) := by
    have hiff := lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph h
    exact hiff.2.mp (hiff.1.mp hclosed.2)
  have hCclosed : IsClosed C := by
    let home := (AffineEquiv.toContinuousAffineEquiv eN.toAffineEquiv).toHomeomorph
    exact (home.isClosed_image (s := epigraph Set.univ h)).2 hclosed_epi
  have hlineal :
      ∀ z,
        z ≠ 0 → z ∈ Set.rayRecessionCone ℝ (closure C) → Aemb z = 0 →
          z ∈ Set.linealitySpace (closure C) := by
    simpa [C, Aemb] using
      (lineality_of_kernel_recession_embedded_epigraph (hclosed := hclosed) (hrec := hrec)
        (A := A) (hA := hA))
  have hmain :=
    LinearMap.closure_recessionCone_image_of_kernel_lineality
      (n := n + 1) (m := m + 1) (C := C) hCne hCconv Aemb hlineal
  have hclosed_emb : IsClosed (Aemb '' C) :=
    closure_eq_iff_isClosed.mp (by simpa only [hCclosed.closure_eq] using hmain.1)
  have himage :
      eM '' (linearMap_prod A '' epigraph Set.univ h) = Aemb '' C :=
    image_linearMap_prod_embedded A
  refine ⟨?_, ?_⟩
  · let home := (AffineEquiv.toContinuousAffineEquiv eM.toAffineEquiv).toHomeomorph
    apply (home.isClosed_image (s := linearMap_prod A '' epigraph Set.univ h)).1
    change IsClosed (eM '' (linearMap_prod A '' epigraph Set.univ h))
    rwa [himage]
  · have hrecC : Set.rayRecessionCone ℝ C = eN '' epigraph Set.univ h0_plus :=
      recessionCone_embedded_epigraph_eq_epigraph_h0_plus hrec
    apply Set.image_injective.mpr eM.injective
    calc
      eM '' Set.rayRecessionCone ℝ (linearMap_prod A '' epigraph Set.univ h) =
          Set.rayRecessionCone ℝ (eM '' (linearMap_prod A '' epigraph Set.univ h)) :=
        (Set.rayRecessionCone_image_linearEquiv _ _).symm
      _ = Aemb '' Set.rayRecessionCone ℝ C := by
        rw [himage]
        simpa only [hCclosed.closure_eq] using hmain.2.1
      _ = eM '' (linearMap_prod A '' epigraph Set.univ h0_plus) := by
        rw [hrecC]
        exact (image_linearMap_prod_embedded A).symm

/-- If the projected recession epigraph is the recession cone of the projected epigraph,
the one-sided kernel condition and positive homogeneity exclude downward vertical directions. -/
private lemma no_downward_vertical_recession_image_epigraph {n m : Nat}
    {h h0_plus : (Fin n → ℝ) → EReal}
    (hpos : PositivelyHomogeneous h0_plus)
    (hproper0 : ProperConvexFunctionOn Set.univ h0_plus)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ z, h0_plus z ≤ 0 → h0_plus (-z) > 0 → A z ≠ 0)
    (hrec : Set.rayRecessionCone ℝ (linearMap_prod A '' epigraph Set.univ h) =
      linearMap_prod A '' epigraph Set.univ h0_plus) :
    ¬ ∃ μ < 0, (0, μ) ∈ Set.rayRecessionCone ℝ
      (linearMap_prod A '' epigraph Set.univ h) := by
  rintro ⟨μ, hμneg, hμrec⟩
  rw [hrec, image_epigraph_linearMap_eq A] at hμrec
  obtain ⟨v, hAv, hle⟩ := hμrec
  have hμle : (μ : EReal) ≤ (0 : EReal) :=
    (EReal.coe_le_coe_iff).2 (le_of_lt hμneg)
  have hle0 : h0_plus v ≤ (0 : EReal) := le_trans hle hμle
  have hneg :
      h0_plus (-v) ≥ -h0_plus v :=
    convexFunction_neg_ge_neg_of_posHom_proper (hpos := hpos) (hproper := hproper0) v
  have hneg' : ((-μ : Real) : EReal) ≤ -h0_plus v := by
    have hneg'' : -(μ : EReal) ≤ -h0_plus v := by
      simpa [neg_le_neg_iff] using hle
    simpa [EReal.coe_neg] using hneg''
  have hμpos : (0 : EReal) < ((-μ : Real) : EReal) := by
    have hμpos' : (0 : Real) < -μ := by linarith
    exact (EReal.coe_lt_coe_iff).2 hμpos'
  have hpos : h0_plus (-v) > (0 : EReal) := by
    have hleμ : ((-μ : Real) : EReal) ≤ h0_plus (-v) := le_trans hneg' hneg
    exact lt_of_lt_of_le hμpos hleμ
  exact (hA v hle0 (by simpa using hpos)) hAv

/-- If the fiber infimum is `⊥`, the closed convex image of the epigraph has a downward
vertical recession direction. -/
private lemma exists_negative_vertical_recession_of_bot {n m : Nat}
    {h : (Fin n → ℝ) → EReal}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hproper : ProperConvexFunctionOn Set.univ h)
    (himage_closed : IsClosed (linearMap_prod A '' epigraph Set.univ h))
    (hEq_epi : epigraph Set.univ (imageUnderLinearMap A h) =
      linearMap_prod A '' epigraph Set.univ h)
    {y : Fin m → ℝ} (hbot : imageUnderLinearMap A h y = ⊥) :
    ∃ μ < 0, (0, μ) ∈ Set.rayRecessionCone ℝ
      (linearMap_prod A '' epigraph Set.univ h) := by
  have hconv := (convex_epigraph_of_convexFunctionOn (hf := hproper.1)).linear_image
    (linearMap_prod A)
  refine ⟨-1, by norm_num, halfline_mem_recessionCone
    (hproper.2.1.image _) himage_closed hconv (x0 := (y, 0)) ?_⟩
  intro t _
  rw [← hEq_epi]
  have hmem : (y, -t) ∈ epigraph Set.univ (imageUnderLinearMap A h) :=
    (mem_epigraph_univ_iff (f := imageUnderLinearMap A h)).2 (by simp [hbot])
  simpa using hmem

/-- For a closed proper convex function `h` with recession epigraph given by the positively
homogeneous proper convex function `h0_plus`, assume that `A z ≠ 0` whenever
`h0_plus z ≤ 0` and `h0_plus (-z) > 0`. The infimum of `h` along the fibers of `A`
is closed and proper convex, and its recession epigraph is the epigraph of the fiber infimum
of `h0_plus`. Every fiber infimum below `⊤` is attained. -/
theorem LinearMap.infimalImage_closed_proper_recession
    {n m : Nat} {h h0_plus : (Fin n → Real) → EReal}
    (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) h)
    (hrec :
      Set.rayRecessionCone ℝ (epigraph (Set.univ : Set (Fin n → Real)) h) =
        epigraph (Set.univ : Set (Fin n → Real)) h0_plus)
    (hpos : PositivelyHomogeneous h0_plus)
    (hproper0 : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) h0_plus)
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hA :
      ∀ z : Fin n → Real,
        h0_plus z ≤ (0 : EReal) → h0_plus (-z) > (0 : EReal) → A z ≠ 0) :
    ERealFunction.ClosedConvexFunction (imageUnderLinearMap A h) ∧
      ProperConvexFunctionOn Set.univ (imageUnderLinearMap A h) ∧
      Set.rayRecessionCone ℝ (epigraph Set.univ (imageUnderLinearMap A h)) =
        epigraph Set.univ (imageUnderLinearMap A h0_plus) ∧
      (∀ y : Fin m → ℝ, imageUnderLinearMap A h y ≠ ⊤ →
        ∃ x : Fin n → ℝ, A x = y ∧ imageUnderLinearMap A h y = h x) := by
  obtain ⟨himage_closed, hrec_image⟩ :=
    closed_image_epigraph_and_recession hclosed hproper hrec A hA
  have hEq_epi : epigraph Set.univ (imageUnderLinearMap A h) =
      linearMap_prod A '' epigraph Set.univ h :=
    epigraph_infimum_eq_image_of_closed_image A himage_closed
  have hclosed_epi : IsClosed (epigraph Set.univ (imageUnderLinearMap A h)) :=
    hEq_epi.symm ▸ himage_closed
  have hconv : ConvexFunction (imageUnderLinearMap A h) :=
    convexFunctionOn_inf_fiber_linearMap A h hproper.1
  have hclosedAh : ERealFunction.ClosedConvexFunction (imageUnderLinearMap A h) := by
    refine ⟨hconv, ?_⟩
    have hiff := lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph
      (imageUnderLinearMap A h)
    exact hiff.1.mpr (hiff.2.mpr hclosed_epi)
  have hproperAh : ProperConvexFunctionOn Set.univ (imageUnderLinearMap A h) := by
    refine ⟨hconv, nonempty_epigraph_linearMap_infimum A hproper.2.1, ?_⟩
    intro y _ hbot
    exact no_downward_vertical_recession_image_epigraph hpos hproper0 A hA hrec_image
      (exists_negative_vertical_recession_of_bot A hproper himage_closed hEq_epi hbot)
  have hclosed_recession : IsClosed (linearMap_prod A '' epigraph Set.univ h0_plus) :=
    hrec_image ▸ recessionCone_isClosed_of_closed himage_closed
  have hEq_recession : epigraph Set.univ (imageUnderLinearMap A h0_plus) =
      linearMap_prod A '' epigraph Set.univ h0_plus :=
    epigraph_infimum_eq_image_of_closed_image A hclosed_recession
  refine ⟨hclosedAh, hproperAh, ?_, ?_⟩
  · rw [hEq_epi, hEq_recession, hrec_image]
  · intro y hy
    have hval := EReal.coe_toReal hy (hproperAh.2.2 y (Set.mem_univ y))
    have hmem : (y, (imageUnderLinearMap A h y).toReal) ∈
        epigraph Set.univ (imageUnderLinearMap A h) :=
      (mem_epigraph_univ_iff (f := imageUnderLinearMap A h)).2 (by rw [hval])
    rw [hEq_epi, image_epigraph_linearMap_eq A] at hmem
    obtain ⟨x, hx, hle⟩ := hmem
    rw [hval] at hle
    have hInf_le : imageUnderLinearMap A h y ≤ h x := by
      rw [imageUnderLinearMap_eq_fiberInfimum]
      exact fiberInfimum_le_of_eq A h hx
    exact ⟨x, hx, le_antisymm hInf_le hle⟩

/-- If `h0_plus` is strictly positive away from zero, then `h0_plus z ≤ 0` forces `z = 0`. -/
private lemma h0_plus_le_zero_imp_zero {n : Nat} {h0_plus : (Fin n → Real) → EReal}
    (hno : ∀ z : Fin n → Real, z ≠ 0 → h0_plus z > (0 : EReal)) :
    ∀ z : Fin n → Real, h0_plus z ≤ (0 : EReal) → z = 0 := by
  intro z hzle
  by_contra hz0
  exact (not_lt_of_ge hzle) (hno z hz0)

/-- If `z = 0` and `h0_plus 0 = 0`, then `h0_plus (-z) = 0`. -/
private lemma h0_plus_neg_eq_zero_of_z_eq_zero {n : Nat} {h0_plus : (Fin n → Real) → EReal}
    (hzero : h0_plus (0 : Fin n → Real) = (0 : EReal)) :
    ∀ z : Fin n → Real, z = 0 → h0_plus (-z) = (0 : EReal) := by
  intro z hz
  simp [hz, hzero]

/-- If `h0_plus` vanishes at zero and is strictly positive away from zero, it satisfies
the one-sided recession kernel condition for every linear map. -/
theorem LinearMap.recession_kernel_condition_of_pos
    {n m : Nat} {h0_plus : (Fin n → Real) → EReal}
    (A : (Fin n → Real) →ₗ[Real] (Fin m → Real))
    (hno : ∀ z : Fin n → Real, z ≠ 0 → h0_plus z > (0 : EReal))
    (hzero : h0_plus (0 : Fin n → Real) = (0 : EReal)) :
    ∀ z : Fin n → Real, h0_plus z ≤ (0 : EReal) → h0_plus (-z) > (0 : EReal) → A z ≠ 0 := by
  intro z hzle hzneg
  have hz : z = 0 :=
    h0_plus_le_zero_imp_zero (hno := hno) z hzle
  have hzero' : h0_plus (-z) = (0 : EReal) :=
    h0_plus_neg_eq_zero_of_z_eq_zero (hzero := hzero) z hz
  have hfalse : False := by
    simp [hzero'] at hzneg
  exact hfalse.elim

/-- A nonempty real-height epigraph with bounded effective domain has no nonzero horizontal
recession direction. Consequently its recession function satisfies the one-sided kernel
condition for every linear map. -/
theorem LinearMap.recession_kernel_condition_of_bounded_effectiveDomain
    {n m : Nat} {h h0_plus : (Fin n → ℝ) → EReal}
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hne : (epigraph Set.univ h).Nonempty)
    (hrec : Set.rayRecessionCone ℝ (epigraph Set.univ h) = epigraph Set.univ h0_plus)
    (hbounded : Bornology.IsBounded (effectiveDomain Set.univ h)) :
    ∀ z, h0_plus z ≤ 0 → h0_plus (-z) > 0 → A z ≠ 0 := by
  intro z hz hneg
  have hzrec : (z, (0 : ℝ)) ∈ Set.rayRecessionCone ℝ (epigraph Set.univ h) := by
    rw [hrec]
    exact (mem_epigraph_univ_iff (f := h0_plus)).2 (by simpa using hz)
  obtain ⟨⟨x, μ⟩, hx⟩ := hne
  have hray : ∀ t : ℝ, 0 ≤ t → x + t • z ∈ effectiveDomain Set.univ h := by
    intro t ht
    refine ⟨μ, ?_⟩
    simpa using Set.mem_rayRecessionCone_iff.mp hzrec hx t ht
  have hzcone := mem_asymptoticCone_of_forall_nonneg_add_smul_mem hray
  have hzero : z = 0 := by
    simpa using asymptoticCone_subset_singleton_of_bounded hbounded hzcone
  subst z
  exact False.elim ((not_lt_of_ge hz) (by simpa using hneg))
