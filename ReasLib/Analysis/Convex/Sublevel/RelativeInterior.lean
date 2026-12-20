/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.FunctionClosure.EuclideanEpigraph
public import ReasLib.Analysis.Convex.Sublevel
public import ReasLib.Analysis.Convex.EpigraphInterior
import ReasLib.Analysis.Convex.RelativeInterior.Continuous
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Linarith

/-!
# Relative interiors and closures of convex sublevel sets

At a real level strictly above the infimum of a proper convex function,
the strict and weak sublevel sets have the same affine span, relative
interior, and closure. Their relative interior consists of the points
in the relative interior of the effective domain where the value is
strictly below the level. Their closure is the weak sublevel set of the
convex-function closure.

For a closed function with relatively open effective domain, the formulas
reduce to taking the relative interior of the weak sublevel or the closure
of the strict sublevel. The module gives a counterexample at the infimum.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 7.
-/

public section

noncomputable section

open scoped Topology Pointwise

/-- If `iInf f < α`, then some point in `ri (dom f)` satisfies `f x < α`. -/
private lemma exists_lt_on_ri_effectiveDomain_of_iInf_lt {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) {α : Real}
    (hα : iInf (fun x => f x) < (α : EReal)) :
    ∃ x ∈
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f),
      f x < (α : EReal) := by
  have hconv : ConvexFunction f := by
    simpa [ConvexFunction] using hf.1
  have hex : ∃ x, f x < (α : EReal) := (iInf_lt_iff).1 hα
  exact
    exists_lt_on_ri_effectiveDomain_of_convexFunction (n := n) (f := f) hconv hex

/-- A point in `ri (dom f)` with `f x < α` yields a point of `ri (epi f)` at height `α`. -/
private lemma exists_riEpigraph_point_at_height {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) {α : Real}
    (hα : iInf (fun x => f x) < (α : EReal)) :
    ∃ x ∈
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f),
      f x < (α : EReal) ∧
        (appendAffineEquiv n 1)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real),
              (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                (fun _ : Fin 1 => α)) ∈ riEpigraph f := by
  have hconv : ConvexFunction f := by
    simpa [ConvexFunction] using hf.1
  obtain ⟨x, hxri, hxlt⟩ :=
    exists_lt_on_ri_effectiveDomain_of_iInf_lt (n := n) (f := f) hf hα
  have hxri' :
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real) ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
    simpa using hxri
  have hri :
      (appendAffineEquiv n 1)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real),
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
              (fun _ : Fin 1 => α)) ∈ riEpigraph f := by
    exact
      (riEpigraph_mem_iff (n := n) (f := f) hconv (x := (x : Fin n → Real)) (μ := α)).2
        ⟨hxri', hxlt, EReal.coe_lt_top α⟩
  exact ⟨x, hxri, hxlt, hri⟩

/-- The horizontal hyperplane at height `α` meets `ri (epi f)` when `α > inf f`. -/
private lemma levelSets_plane_meets_riEpigraph {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) {α : Real}
    (hα : iInf (fun x => f x) < (α : EReal)) :
    let C : Set (EuclideanSpace Real (Fin (n + 1))) :=
      euclideanEpigraph f
    let zα : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => α)
    let φ : EuclideanSpace Real (Fin (n + 1)) →ₗ[Real] EuclideanSpace Real (Fin 1) :=
      (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin n))
            (M₂ := EuclideanSpace Real (Fin 1))).comp
        (appendAffineEquiv n 1).symm.linear.toLinearMap
    let M : AffineSubspace Real (EuclideanSpace Real (Fin (n + 1))) :=
      AffineSubspace.mk' (appendAffineEquiv n 1 (0, zα)) (LinearMap.ker φ)
    ((M : Set _) ∩ euclideanRelativeInterior (n + 1) C).Nonempty := by
  classical
  intro C zα φ M
  obtain ⟨x, hxri, hxlt, hri⟩ :=
    exists_riEpigraph_point_at_height (n := n) (f := f) hf hα
  set y : EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real) with hy
  have hlin : ∀ u, appendAffineEquiv n 1 u = (appendAffineEquiv n 1).linear u := by
    intro u
    simpa using congrArg (fun g => g u) (appendAffineEquiv_eq_linear_toAffineEquiv n 1)
  have hsymm_linear :
      (appendAffineEquiv n 1).linear.symm (appendAffineEquiv n 1 (y, zα)) = (y, zα) := by
    simp [hlin]
  have hphi : φ (appendAffineEquiv n 1 (y, zα)) = zα := by
    simp [φ, LinearMap.comp_apply, hsymm_linear]
  have hphi0 : φ (appendAffineEquiv n 1 (0, zα)) = zα := by
    have hsymm_linear0 :
        (appendAffineEquiv n 1).linear.symm (appendAffineEquiv n 1 (0, zα)) = (0, zα) := by
      simp [hlin]
    simp [φ, LinearMap.comp_apply, hsymm_linear0]
  have hker :
      appendAffineEquiv n 1 (y, zα) -ᵥ appendAffineEquiv n 1 (0, zα) ∈ LinearMap.ker φ := by
    have :
        φ (appendAffineEquiv n 1 (y, zα) -ᵥ appendAffineEquiv n 1 (0, zα)) = 0 := by
      simp [vsub_eq_sub, map_sub, hphi, hphi0]
    simpa [LinearMap.mem_ker] using this
  have hmemM : appendAffineEquiv n 1 (y, zα) ∈ (M : Set _) := by
    simpa [M] using hker
  have hri' : appendAffineEquiv n 1 (y, zα) ∈ euclideanRelativeInterior (n + 1) C := by
    simpa [riEpigraph, euclideanEpigraph, C, y, zα] using hri
  exact ⟨appendAffineEquiv n 1 (y, zα), ⟨hmemM, hri'⟩⟩

/-- Points of the form `appendAffineEquiv n 1 (y, zα)` lie in the horizontal plane `M`. -/
private lemma appendAffineEquiv_mem_horizontal_plane {n : Nat} {α : Real}
    (y : EuclideanSpace Real (Fin n)) :
    let zα : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => α)
    let φ : EuclideanSpace Real (Fin (n + 1)) →ₗ[Real] EuclideanSpace Real (Fin 1) :=
      (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin n))
            (M₂ := EuclideanSpace Real (Fin 1))).comp
        (appendAffineEquiv n 1).symm.linear.toLinearMap
    let M : AffineSubspace Real (EuclideanSpace Real (Fin (n + 1))) :=
      AffineSubspace.mk' (appendAffineEquiv n 1 (0, zα)) (LinearMap.ker φ)
    appendAffineEquiv n 1 (y, zα) ∈ (M : Set _) := by
  classical
  intro zα φ M
  have hlin : ∀ u, appendAffineEquiv n 1 u = (appendAffineEquiv n 1).linear u := by
    intro u
    simpa using congrArg (fun g => g u) (appendAffineEquiv_eq_linear_toAffineEquiv n 1)
  have hsymm_linear :
      (appendAffineEquiv n 1).linear.symm (appendAffineEquiv n 1 (y, zα)) = (y, zα) := by
    simp [hlin]
  have hphi : φ (appendAffineEquiv n 1 (y, zα)) = zα := by
    simp [φ, LinearMap.comp_apply, hsymm_linear]
  have hphi0 : φ (appendAffineEquiv n 1 (0, zα)) = zα := by
    have hsymm_linear0 :
        (appendAffineEquiv n 1).linear.symm (appendAffineEquiv n 1 (0, zα)) = (0, zα) := by
      simp [hlin]
    simp [φ, LinearMap.comp_apply, hsymm_linear0]
  have hker :
      appendAffineEquiv n 1 (y, zα) -ᵥ appendAffineEquiv n 1 (0, zα) ∈ LinearMap.ker φ := by
    have :
        φ (appendAffineEquiv n 1 (y, zα) -ᵥ appendAffineEquiv n 1 (0, zα)) = 0 := by
      simp [vsub_eq_sub, map_sub, hphi, hphi0]
    simpa [LinearMap.mem_ker] using this
  simpa [M] using hker

/-- The horizontal slice of the embedded epigraph is the image of the `≤`-sublevel set. -/
private lemma levelSets_horizontal_slice_image {n : Nat} {f : (Fin n → Real) → EReal} {α : Real} :
    let sublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.realSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    let C : Set (EuclideanSpace Real (Fin (n + 1))) :=
      euclideanEpigraph f
    let zα : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => α)
    let φ : EuclideanSpace Real (Fin (n + 1)) →ₗ[Real] EuclideanSpace Real (Fin 1) :=
      (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin n))
            (M₂ := EuclideanSpace Real (Fin 1))).comp
        (appendAffineEquiv n 1).symm.linear.toLinearMap
    let M : AffineSubspace Real (EuclideanSpace Real (Fin (n + 1))) :=
      AffineSubspace.mk' (appendAffineEquiv n 1 (0, zα)) (LinearMap.ker φ)
    let g : EuclideanSpace Real (Fin n) → EuclideanSpace Real (Fin (n + 1)) :=
      fun x =>
        appendAffineEquiv n 1
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real), zα)
    g '' sublevel = (M : Set _) ∩ C := by
  classical
  intro sublevel C zα φ M g
  ext w; constructor
  · rintro ⟨x, hx, rfl⟩
    have hC' :
        appendAffineEquiv n 1
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real), zα) ∈ C := by
      exact
        (mem_euclidean_epigraph_iff (f := f) (x : Fin n → Real) α).2 hx
    have hC : g x ∈ C := by
      simpa [g] using hC'
    have hM : g x ∈ (M : Set _) := by
      set y : EuclideanSpace Real (Fin n) :=
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real)
      have hM' : appendAffineEquiv n 1 (y, zα) ∈ (M : Set _) := by
        simpa [M, zα, φ] using
          (appendAffineEquiv_mem_horizontal_plane (n := n) (α := α) (y := y))
      simpa [g, y] using hM'
    exact ⟨hM, hC⟩
  · rintro ⟨hwM, hwC⟩
    rcases (appendAffineEquiv n 1).surjective w with ⟨⟨y, z⟩, rfl⟩
    have hlin : ∀ u, appendAffineEquiv n 1 u = (appendAffineEquiv n 1).linear u := by
      intro u
      simpa using congrArg (fun g => g u) (appendAffineEquiv_eq_linear_toAffineEquiv n 1)
    have hsymm_linear :
        (appendAffineEquiv n 1).linear.symm (appendAffineEquiv n 1 (y, z)) = (y, z) := by
      simp [hlin]
    have hphi : φ (appendAffineEquiv n 1 (y, z)) = z := by
      simp [φ, LinearMap.comp_apply, hsymm_linear]
    have hsymm_linear0 :
        (appendAffineEquiv n 1).linear.symm (appendAffineEquiv n 1 (0, zα)) = (0, zα) := by
      simp [hlin]
    have hphi0 : φ (appendAffineEquiv n 1 (0, zα)) = zα := by
      simp [φ, LinearMap.comp_apply, hsymm_linear0]
    have hker :
        appendAffineEquiv n 1 (y, z) -ᵥ appendAffineEquiv n 1 (0, zα) ∈ LinearMap.ker φ := by
      have hmem : appendAffineEquiv n 1 (y, z) ∈ (M : Set _) := by
        simpa using hwM
      simpa [M] using (AffineSubspace.mem_mk').1 hmem
    have hphi_sub :
        φ (appendAffineEquiv n 1 (y, z) -ᵥ appendAffineEquiv n 1 (0, zα)) = 0 := by
      simpa [LinearMap.mem_ker] using hker
    have hphi_eq :
        φ (appendAffineEquiv n 1 (y, z)) = φ (appendAffineEquiv n 1 (0, zα)) := by
      have hphi_sub' :
          φ (appendAffineEquiv n 1 (y, z)) -
              φ (appendAffineEquiv n 1 (0, zα)) = 0 := by
        simpa [vsub_eq_sub, map_sub] using hphi_sub
      exact sub_eq_zero.mp hphi_sub'
    have hz : z = zα := by
      simpa [hphi, hphi0] using hphi_eq
    have hwC' : appendAffineEquiv n 1 (y, zα) ∈ C := by
      simpa [hz] using hwC
    have hy_mem : f (y : Fin n → Real) ≤ (α : EReal) := by
      have hwC'' : appendAffineEquiv n 1 (y, zα) ∈ C := hwC'
      have := (mem_euclidean_epigraph_iff (f := f) (y : Fin n → Real) α).1 hwC''
      simpa using this
    refine ⟨y, ?_, ?_⟩
    · simpa [sublevel] using hy_mem
    · simp [g, hz]

/-- The horizontal slice map is a homeomorphism onto the plane `M`. -/
private lemma horizontal_slice_homeomorph {n : Nat} {α : Real} :
    let zα : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => α)
    let φ : EuclideanSpace Real (Fin (n + 1)) →ₗ[Real] EuclideanSpace Real (Fin 1) :=
      (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin n))
            (M₂ := EuclideanSpace Real (Fin 1))).comp
        (appendAffineEquiv n 1).symm.linear.toLinearMap
    let M : AffineSubspace Real (EuclideanSpace Real (Fin (n + 1))) :=
      AffineSubspace.mk' (appendAffineEquiv n 1 (0, zα)) (LinearMap.ker φ)
    let g : EuclideanSpace Real (Fin n) → EuclideanSpace Real (Fin (n + 1)) :=
      fun x =>
        appendAffineEquiv n 1
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real), zα)
    ∃ gM : EuclideanSpace Real (Fin n) ≃ₜ M,
      ∀ x, (gM x).1 = g x := by
  classical
  intro zα φ M g
  have hg_mem : ∀ x, g x ∈ (M : Set _) := by
    intro x
    set y : EuclideanSpace Real (Fin n) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real)
    have hy : appendAffineEquiv n 1 (y, zα) ∈ (M : Set _) := by
      simpa [M, zα, φ] using
        (appendAffineEquiv_mem_horizontal_plane (n := n) (α := α) (y := y))
    simpa [g, y] using hy
  let gM_fun : EuclideanSpace Real (Fin n) → M :=
    fun x => ⟨g x, hg_mem x⟩
  let gM_inv : M → EuclideanSpace Real (Fin n) :=
    fun w => ((appendAffineEquiv n 1).symm w.1).1
  have hleft : ∀ x, gM_inv (gM_fun x) = x := by
    intro x
    simp [gM_fun, gM_inv, g]
  have hright : ∀ w, gM_fun (gM_inv w) = w := by
    rintro ⟨w, hwM⟩
    rcases (appendAffineEquiv n 1).surjective w with ⟨⟨y, z⟩, rfl⟩
    have hlin : ∀ u, appendAffineEquiv n 1 u = (appendAffineEquiv n 1).linear u := by
      intro u
      simpa using congrArg (fun g => g u) (appendAffineEquiv_eq_linear_toAffineEquiv n 1)
    have hsymm_linear :
        (appendAffineEquiv n 1).linear.symm (appendAffineEquiv n 1 (y, z)) = (y, z) := by
      simp [hlin]
    have hphi : φ (appendAffineEquiv n 1 (y, z)) = z := by
      simp [φ, LinearMap.comp_apply, hsymm_linear]
    have hsymm_linear0 :
        (appendAffineEquiv n 1).linear.symm (appendAffineEquiv n 1 (0, zα)) = (0, zα) := by
      simp [hlin]
    have hphi0 : φ (appendAffineEquiv n 1 (0, zα)) = zα := by
      simp [φ, LinearMap.comp_apply, hsymm_linear0]
    have hker :
        appendAffineEquiv n 1 (y, z) -ᵥ appendAffineEquiv n 1 (0, zα) ∈ LinearMap.ker φ := by
      have hmem : appendAffineEquiv n 1 (y, z) ∈ (M : Set _) := by
        simpa using hwM
      simpa [M] using (AffineSubspace.mem_mk').1 hmem
    have hphi_sub :
        φ (appendAffineEquiv n 1 (y, z) -ᵥ appendAffineEquiv n 1 (0, zα)) = 0 := by
      simpa [LinearMap.mem_ker] using hker
    have hphi_eq :
        φ (appendAffineEquiv n 1 (y, z)) = φ (appendAffineEquiv n 1 (0, zα)) := by
      have hphi_sub' :
          φ (appendAffineEquiv n 1 (y, z)) -
              φ (appendAffineEquiv n 1 (0, zα)) = 0 := by
        simpa [vsub_eq_sub, map_sub] using hphi_sub
      exact sub_eq_zero.mp hphi_sub'
    have hz : z = zα := by
      simpa [hphi, hphi0] using hphi_eq
    apply Subtype.ext
    simp [gM_fun, gM_inv, g, hz]
  have hcont_g : Continuous g := by
    have hcont_append : Continuous (appendAffineEquiv n 1 : _ → _) :=
      (appendAffineEquiv n 1).continuous_of_finiteDimensional
    have hcont_inner :
        Continuous fun x : EuclideanSpace Real (Fin n) => (x, zα) := by
      fun_prop
    have hg' : g = fun x => appendAffineEquiv n 1 (x, zα) := by
      funext x
      simp [g]
    simpa [hg'] using! hcont_append.comp hcont_inner
  refine ⟨
    { toEquiv :=
        { toFun := gM_fun
          invFun := gM_inv
          left_inv := hleft
          right_inv := hright }
      continuous_toFun := (hcont_g.subtype_mk fun x => hg_mem x)
      continuous_invFun := by
        have hcont_append_symm : Continuous ((appendAffineEquiv n 1).symm : _ → _) :=
          (appendAffineEquiv n 1).symm.continuous_of_finiteDimensional
        have hcont_comp :
            Continuous fun w : M => (appendAffineEquiv n 1).symm w.1 :=
          hcont_append_symm.comp continuous_subtype_val
        simpa [gM_inv] using! (continuous_fst.comp hcont_comp) }, ?_⟩
  intro x
  rfl

set_option maxHeartbeats 600000 in
/-- If a horizontal plane meets the relative interior of a convex Euclidean epigraph,
closing or taking the relative interior of its weak sublevel is computed by slicing
the corresponding closure or relative interior of the epigraph. -/
private lemma levelSets_horizontal_slice_preimage_closure_ri {n : Nat} {f : (Fin n → Real) → EReal}
    {α : Real} :
    let sublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.realSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    let C : Set (EuclideanSpace Real (Fin (n + 1))) :=
      euclideanEpigraph f
    let zα : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => α)
    let φ : EuclideanSpace Real (Fin (n + 1)) →ₗ[Real] EuclideanSpace Real (Fin 1) :=
      (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin n))
            (M₂ := EuclideanSpace Real (Fin 1))).comp
        (appendAffineEquiv n 1).symm.linear.toLinearMap
    let M : AffineSubspace Real (EuclideanSpace Real (Fin (n + 1))) :=
      AffineSubspace.mk' (appendAffineEquiv n 1 (0, zα)) (LinearMap.ker φ)
    let g : EuclideanSpace Real (Fin n) → EuclideanSpace Real (Fin (n + 1)) :=
      fun x =>
        appendAffineEquiv n 1
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real), zα)
    Convex Real C →
    ((M : Set _) ∩ euclideanRelativeInterior (n + 1) C).Nonempty →
    closure sublevel = g ⁻¹' ((M : Set _) ∩ closure C) ∧
      euclideanRelativeInterior n sublevel =
        g ⁻¹' ((M : Set _) ∩ euclideanRelativeInterior (n + 1) C) := by
  classical
  intro sublevel C zα φ M g hC hM
  obtain ⟨gM, hgM⟩ := horizontal_slice_homeomorph (n := n) (α := α)
  have himage : g '' sublevel = (M : Set _) ∩ C := by
    simpa [sublevel, C, zα, φ, M, g] using
      (levelSets_horizontal_slice_image (n := n) (f := f) (α := α))
  have himage_sub :
      gM '' sublevel = {x : M | (x : EuclideanSpace Real (Fin (n + 1))) ∈ C} := by
    ext w; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : g x ∈ (M : Set _) ∩ C := by
        have : g x ∈ g '' sublevel := ⟨x, hx, rfl⟩
        simpa [himage] using this
      change (gM x : EuclideanSpace Real (Fin (n + 1))) ∈ C
      have hxg : (gM x : EuclideanSpace Real (Fin (n + 1))) = g x := by
        simpa using! hgM x
      rw [hxg]
      exact hx'.2
    · intro hwC
      have hwMC : (w : EuclideanSpace Real (Fin (n + 1))) ∈ (M : Set _) ∩ C :=
        ⟨w.property, hwC⟩
      have hwimage : (w : EuclideanSpace Real (Fin (n + 1))) ∈ g '' sublevel := by
        simpa [himage] using hwMC
      rcases hwimage with ⟨x, hx, hxg⟩
      refine ⟨x, hx, ?_⟩
      apply Subtype.ext
      have hxg' : (gM x : EuclideanSpace Real (Fin (n + 1))) = g x := by
        simpa using! hgM x
      -- compare underlying points in the ambient space
      calc
        (gM x : EuclideanSpace Real (Fin (n + 1))) = g x := hxg'
        _ = w := hxg
  have hri_cl :
      euclideanRelativeInterior (n + 1) ((M : Set _) ∩ C) =
          (M : Set _) ∩ euclideanRelativeInterior (n + 1) C ∧
        closure ((M : Set _) ∩ C) = (M : Set _) ∩ closure C :=
    euclideanRelativeInterior_inter_affineSubspace_eq_and_closure_eq
      (n := n + 1) (C := C) hC M hM
  have hclosure_sub :
      closure sublevel = g ⁻¹' ((M : Set _) ∩ closure C) := by
    set sM : Set M := {x : M | (x : EuclideanSpace Real (Fin (n + 1))) ∈ C}
    have hpreimage : gM ⁻¹' sM = sublevel := by
      -- rewrite the target using the image description
      rw [←himage_sub]
      exact Set.preimage_image_eq (f := gM) (s := sublevel) gM.injective
    have hpre : gM ⁻¹' closure sM = closure sublevel := by
      calc
        gM ⁻¹' closure sM = closure (gM ⁻¹' sM) := gM.preimage_closure (s := sM)
        _ = closure sublevel := by rw [hpreimage]
    have hclosure_subtype :
        closure sM =
          (Subtype.val : M → EuclideanSpace Real (Fin (n + 1))) ⁻¹'
            closure ((Subtype.val : M → EuclideanSpace Real (Fin (n + 1))) '' sM) := by
      simpa using
        (Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image (s := sM))
    have himage_subtype :
        (Subtype.val : M → EuclideanSpace Real (Fin (n + 1))) '' sM =
          (M : Set _) ∩ C := by
      ext x; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, hx⟩
      · rintro ⟨hxM, hxC⟩
        exact ⟨⟨x, hxM⟩, hxC, rfl⟩
    have hpre0 : closure sublevel = gM ⁻¹' closure sM := by
      simpa using hpre.symm
    calc
      closure sublevel = gM ⁻¹' closure sM := hpre0
      _ =
          gM ⁻¹' ((Subtype.val : M → EuclideanSpace Real (Fin (n + 1))) ⁻¹'
            closure ((M : Set _) ∩ C)) := by
        rw [himage_subtype] at hclosure_subtype
        exact congrArg (Set.preimage gM) hclosure_subtype
      _ = g ⁻¹' closure ((M : Set _) ∩ C) := by
        ext x; constructor
        · intro hx
          have hx' :
              (gM x : EuclideanSpace Real (Fin (n + 1))) ∈ closure ((M : Set _) ∩ C) := by
            exact Set.mem_preimage.mp (Set.mem_preimage.mp hx)
          have hxg : (gM x : EuclideanSpace Real (Fin (n + 1))) = g x := by
            dsimp [g]
            exact hgM x
          have : g x ∈ closure ((M : Set _) ∩ C) := by
            rw [← hxg]
            exact hx'
          simpa [Set.mem_preimage] using this
        · intro hx
          have hx' : g x ∈ closure ((M : Set _) ∩ C) := by
            simpa [Set.mem_preimage] using hx
          have hxg : (gM x : EuclideanSpace Real (Fin (n + 1))) = g x := by
            dsimp [g]
            exact hgM x
          have : (gM x : EuclideanSpace Real (Fin (n + 1))) ∈ closure ((M : Set _) ∩ C) := by
            rw [hxg]
            exact hx'
          exact Set.mem_preimage.mpr (Set.mem_preimage.mpr this)
      _ = g ⁻¹' ((M : Set _) ∩ closure C) := by
        simp [hri_cl.2]
  have hri_sub :
      euclideanRelativeInterior n sublevel =
        g ⁻¹' ((M : Set _) ∩ euclideanRelativeInterior (n + 1) C) := by
    have hri_image :
        euclideanRelativeInterior (n + 1) ((M : Set _) ∩ C) =
          g '' euclideanRelativeInterior n sublevel := by
      -- Use linear part of the horizontal slice and translation.
      let Lprod :
          EuclideanSpace Real (Fin n) →ₗ[Real]
            (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1)) :=
        LinearMap.inl (R := Real)
          (M := EuclideanSpace Real (Fin n)) (M₂ := EuclideanSpace Real (Fin 1))
      let L :
          EuclideanSpace Real (Fin n) →ₗ[Real] EuclideanSpace Real (Fin (n + 1)) :=
        (appendAffineEquiv n 1).linear.comp Lprod
      let A : EuclideanSpace Real (Fin n) →ᵃ[Real] EuclideanSpace Real (Fin (n + 1)) :=
        L.toAffineMap
      let p : EuclideanSpace Real (Fin (n + 1)) := appendAffineEquiv n 1 (0, zα)
      let e : EuclideanSpace Real (Fin (n + 1)) ≃ᵃ[Real] EuclideanSpace Real (Fin (n + 1)) :=
        AffineEquiv.vaddConst (k := Real)
          (V₁ := EuclideanSpace Real (Fin (n + 1)))
          (P₁ := EuclideanSpace Real (Fin (n + 1))) (b := p)
      have hg_eq : ∀ x, g x = e (A x) := by
        intro x
        have hlin : ∀ u, appendAffineEquiv n 1 u = (appendAffineEquiv n 1).linear u := by
          intro u
          simpa using
            congrArg (fun g => g u) (appendAffineEquiv_eq_linear_toAffineEquiv n 1)
        have hx :
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real) = x := by
          simp
        have hg' : g x = (appendAffineEquiv n 1).linear (x, zα) := by
          simp [g, hlin]
        have hA' : A x = (appendAffineEquiv n 1).linear (x, 0) := by
          simp [A, L, Lprod]
        have hp' : p = (appendAffineEquiv n 1).linear (0, zα) := by
          simp [p, hlin]
        have hsum : (x, zα) = (x, 0) + (0, zα) := by
          ext <;> simp
        calc
          g x = (appendAffineEquiv n 1).linear (x, zα) := hg'
          _ =
              (appendAffineEquiv n 1).linear (x, 0) +
                (appendAffineEquiv n 1).linear (0, zα) := by
              calc
                (appendAffineEquiv n 1).linear (x, zα) =
                    (appendAffineEquiv n 1).linear ((x, 0) + (0, zα)) := by
                      rw [hsum]
                _ =
                    (appendAffineEquiv n 1).linear (x, 0) +
                      (appendAffineEquiv n 1).linear (0, zα) := by
                      simpa using
                        (map_add (appendAffineEquiv n 1).linear (x, 0) (0, zα))
          _ = A x + p := by
            simp [hA', hp']
          _ = e (A x) := by
            simp [e, vadd_eq_add]
      have hconv_sub :
          Convex ℝ sublevel := by
        have hconv_MC : Convex ℝ ((M : Set _) ∩ C) := by
          exact (AffineSubspace.convex (Q := M)).inter hC
        have hg_inj : Function.Injective g := by
          intro x y hxy
          have hgm : gM x = gM y := by
            apply Subtype.ext
            have hxg : (gM x : EuclideanSpace Real (Fin (n + 1))) = g x := by
              dsimp [g]
              exact hgM x
            have hyg : (gM y : EuclideanSpace Real (Fin (n + 1))) = g y := by
              dsimp [g]
              exact hgM y
            rw [hxg, hyg]
            exact hxy
          exact gM.injective hgm
        have hpreimage :
            sublevel = g ⁻¹' ((M : Set _) ∩ C) := by
          calc
            sublevel = g ⁻¹' (g '' sublevel) := by
              simpa using (Set.preimage_image_eq (f := g) (s := sublevel) hg_inj).symm
            _ = g ⁻¹' ((M : Set _) ∩ C) := by
              simp [himage]
        have hconv_pre :
            Convex ℝ (g ⁻¹' ((M : Set _) ∩ C)) := by
          let g_aff :
              EuclideanSpace Real (Fin n) →ᵃ[Real] EuclideanSpace Real (Fin (n + 1)) :=
            (e.toAffineMap).comp A
          have hgaff : Convex ℝ (g_aff ⁻¹' ((M : Set _) ∩ C)) :=
            (Convex.affine_preimage (f := g_aff) hconv_MC)
          have hg_aff : ∀ x, g_aff x = g x := by
            intro x
            simp [g_aff, AffineMap.comp_apply, hg_eq]
          have hpre :
              g_aff ⁻¹' ((M : Set _) ∩ C) = g ⁻¹' ((M : Set _) ∩ C) := by
            ext x; constructor <;> intro hx
            · simpa [Set.mem_preimage, hg_aff] using hx
            · simpa [Set.mem_preimage, (hg_aff x).symm] using hx
          simpa [hpre] using hgaff
        simpa [hpreimage] using hconv_pre
      have hri_A :
          euclideanRelativeInterior (n + 1) (A '' sublevel) =
            A '' euclideanRelativeInterior n sublevel :=
        (euclideanRelativeInterior_image_linearMap_eq_and_image_closure_subset
          n (n + 1) sublevel hconv_sub L).1
      have hri_trans :
          euclideanRelativeInterior (n + 1) (g '' sublevel) =
            e '' euclideanRelativeInterior (n + 1) (A '' sublevel) := by
        simpa [hg_eq, Set.image_image] using
          (euclideanRelativeInterior_image_affineEquiv (n := n + 1)
            (C := A '' sublevel) (e := e))
      have hri_trans' :
          euclideanRelativeInterior (n + 1) (g '' sublevel) =
            g '' euclideanRelativeInterior n sublevel := by
        simpa [hg_eq, Set.image_image, hri_A] using hri_trans
      simpa [himage] using hri_trans'
    have hpreimage :
        g ⁻¹' (euclideanRelativeInterior (n + 1) ((M : Set _) ∩ C)) =
          euclideanRelativeInterior n sublevel := by
      -- use injectivity of g to pull back the image
      have hg_inj : Function.Injective g := by
        intro x y hxy
        have hgm : gM x = gM y := by
          apply Subtype.ext
          have hxg : (gM x : EuclideanSpace Real (Fin (n + 1))) = g x := by
            dsimp [g]
            exact hgM x
          have hyg : (gM y : EuclideanSpace Real (Fin (n + 1))) = g y := by
            dsimp [g]
            exact hgM y
          rw [hxg, hyg]
          exact hxy
        exact gM.injective hgm
      have hpre :
          g ⁻¹' (g '' euclideanRelativeInterior n sublevel) =
            euclideanRelativeInterior n sublevel := by
        ext x; constructor
        · intro hx
          rcases hx with ⟨y, hy, hgy⟩
          have hxy : x = y := by
            exact hg_inj hgy.symm
          simpa [hxy] using hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      rw [hri_image]
      exact hpre
    have hpreimage' := hpreimage.symm
    rw [hri_cl.1] at hpreimage'
    exact hpreimage'
  exact ⟨hclosure_sub, hri_sub⟩

/-- For a proper convex function at a real threshold above its infimum, the weak sublevel
lies in the closure of the strict sublevel in Euclidean coordinates. -/
theorem sublevel_subset_closure_strictSublevel {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) {α : Real}
    (hα : iInf (fun x => f x) < (α : EReal)) :
    let sublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.realSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    let strictSublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.strictRealSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    sublevel ⊆ closure strictSublevel := by
  classical
  intro sublevel strictSublevel
  have hex : ∃ y : Fin n → Real, f y < (α : EReal) := (iInf_lt_iff).1 hα
  rcases hex with ⟨y, hy⟩
  set yE : EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm y
  have hy' : f (yE : Fin n → Real) < (α : EReal) := by
    simpa [yE] using hy
  rcases ereal_exists_real_between_of_lt (h := hy') with ⟨v, hvle, hvlt⟩
  have hconv_epi : Convex ℝ (epigraph (Set.univ : Set (Fin n → Real)) f) := by
    simpa [ConvexFunctionOn] using hf.1
  intro x hx
  have hxle : f (x : Fin n → Real) ≤ (α : EReal) := by
    simpa [sublevel] using hx
  have hsegment : openSegment ℝ x yE ⊆ strictSublevel := by
    intro z hz
    have hz' :
        z ∈ (fun t => (1 - t) • x + t • yE) '' Set.Ioo (0 : Real) 1 := by
      simpa [openSegment_eq_image (𝕜 := Real) x yE] using hz
    rcases hz' with ⟨t, ht, rfl⟩
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hle :
        f ((1 - t) • x + t • yE) ≤ (((1 - t) * α + t * v : Real) : EReal) := by
      have ht0' : 0 ≤ t := le_of_lt ht0
      have ht1' : t ≤ 1 := le_of_lt ht1
      simpa using
        (epigraph_combo_ineq_aux (S := (Set.univ : Set (Fin n → Real))) (f := f)
          (x := (x : Fin n → Real)) (y := (yE : Fin n → Real)) (μ := α) (v := v)
          hconv_epi (by simp) (by simp) hxle hvle ht0' ht1')
    have hlt_real : (1 - t) * α + t * v < α := by
      nlinarith
    have hlt : (((1 - t) * α + t * v : Real) : EReal) < (α : EReal) :=
      (EReal.coe_lt_coe_iff).2 hlt_real
    have hlt' : f ((1 - t) • x + t • yE) < (α : EReal) := lt_of_le_of_lt hle hlt
    simpa [strictSublevel] using hlt'
  have hxcl :
      x ∈ closure (openSegment ℝ x yE) :=
    (segment_subset_closure_openSegment (𝕜 := Real) (x := x) (y := yE))
      (left_mem_segment (𝕜 := Real) x yE)
  exact (closure_mono hsegment) hxcl

/-- The strict inequality set is relatively open in `affineSpan domf`. -/
private lemma ri_domf_lt_open {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) {α : Real} :
    let domf : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) f
    let s : Set (EuclideanSpace Real (Fin n)) :=
      {x | x ∈ euclideanRelativeInterior n domf ∧ f (x : Fin n → Real) < (α : EReal)}
    IsOpen {x : affineSpan Real domf | (x : EuclideanSpace Real (Fin n)) ∈ s} := by
  classical
  intro domf s
  have hri_open :
      IsOpen {x : affineSpan Real domf |
        (x : EuclideanSpace Real (Fin n)) ∈ euclideanRelativeInterior n domf} := by
    obtain ⟨U, hU, hri⟩ := exists_isOpen_intrinsicInterior_eq_inter_affineSpan ℝ domf
    rw [euclideanRelativeInterior_eq_intrinsicInterior, hri]
    have heq : {x : affineSpan ℝ domf |
        (x : EuclideanSpace ℝ (Fin n)) ∈ U ∩ (affineSpan ℝ domf : Set _)} =
        (Subtype.val : affineSpan ℝ domf → EuclideanSpace ℝ (Fin n)) ⁻¹' U := by
      ext x
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property⟩⟩
    rw [heq]
    exact hU.preimage continuous_subtype_val
  let A : AffineSubspace Real (EuclideanSpace Real (Fin n)) := affineSpan Real domf
  have hcont :
      ContinuousOn (fun x : EuclideanSpace Real (Fin n) => f x)
        (euclideanRelativeInterior n domf) := by
    simpa [domf] using
      (convexFunction_continuousOn_ri_effectiveDomain_of_proper (f := f) hf)
  have hcont_sub :
      ContinuousOn (fun x : A => f (x : EuclideanSpace Real (Fin n)))
        {x : A | (x : EuclideanSpace Real (Fin n)) ∈ euclideanRelativeInterior n domf} := by
    refine hcont.comp (s := {x : A |
      (x : EuclideanSpace Real (Fin n)) ∈ euclideanRelativeInterior n domf}) ?_ ?_
    · simpa using
        (continuous_subtype_val : Continuous (fun x : A =>
          (x : EuclideanSpace Real (Fin n)))).continuousOn
    · intro x hx
      simpa using hx
  have hpre :
      {x : A | (x : EuclideanSpace Real (Fin n)) ∈ s} =
        {x : A | (x : EuclideanSpace Real (Fin n)) ∈ euclideanRelativeInterior n domf} ∩
          (fun x : A => f (x : EuclideanSpace Real (Fin n))) ⁻¹' Set.Iio (α : EReal) := by
    ext x; constructor
    · intro hx
      exact ⟨hx.1, hx.2⟩
    · intro hx
      exact ⟨hx.1, hx.2⟩
  have hopen_Iio : IsOpen (Set.Iio (α : EReal)) := isOpen_Iio
  have hsopen :
      IsOpen
        ({x : A | (x : EuclideanSpace Real (Fin n)) ∈ euclideanRelativeInterior n domf} ∩
          (fun x : A => f (x : EuclideanSpace Real (Fin n))) ⁻¹' Set.Iio (α : EReal)) :=
    hcont_sub.isOpen_inter_preimage hri_open hopen_Iio
  simpa [hpre] using! hsopen

/-- A nonempty relatively open subset of an affine subspace has full affine span. -/
private lemma affineSpan_eq_of_nonempty_relOpen {n : Nat}
    (A : AffineSubspace Real (EuclideanSpace Real (Fin n))) [nonemptyA : Nonempty A]
    {s : Set (EuclideanSpace Real (Fin n))}
    (hsA : s ⊆ (A : Set (EuclideanSpace Real (Fin n))))
    (hsne : s.Nonempty)
    (hsopen : IsOpen {x : A | (x : EuclideanSpace Real (Fin n)) ∈ s}) :
    affineSpan Real s = A := by
  classical
  let s' : Set A := {x : A | (x : EuclideanSpace Real (Fin n)) ∈ s}
  have hs'ne : s'.Nonempty := by
    obtain ⟨x, hx⟩ := hsne
    exact ⟨⟨x, hsA hx⟩, hx⟩
  have hs'open : IsOpen s' := hsopen
  have hspan' : affineSpan Real s' = (⊤ : AffineSubspace Real A) :=
    (IsOpen.affineSpan_eq_top hs'open hs'ne)
  have himage :
      (fun x : A => (x : EuclideanSpace Real (Fin n))) '' s' = s := by
    ext x; constructor
    · rintro ⟨x', hx', rfl⟩
      exact hx'
    · intro hx
      exact ⟨⟨x, hsA hx⟩, by simpa [s'] using hx, rfl⟩
  have hmap :
      (affineSpan Real s').map (AffineSubspace.subtype A) = affineSpan Real s := by
    simpa [himage] using
      (AffineSubspace.map_span (k := Real)
        (f := (AffineSubspace.subtype A)) (s := s'))
  have hmap_top :
      (⊤ : AffineSubspace Real A).map (AffineSubspace.subtype A) = A := by
    ext x; constructor
    · rintro ⟨x', -, rfl⟩
      exact x'.property
    · intro hx
      exact ⟨⟨x, hx⟩, by simp, rfl⟩
  calc
    affineSpan Real s =
        (affineSpan Real s').map (AffineSubspace.subtype A) := by
          symm
          exact hmap
    _ = (⊤ : AffineSubspace Real A).map (AffineSubspace.subtype A) := by
          simp [hspan']
    _ = A := hmap_top

/-- At a real threshold strictly above the infimum of a proper convex function,
both Euclidean sublevels have the affine span of the effective domain. -/
theorem properConvexFunction_sublevel_affineSpan_eq {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    {α : Real} (hα : iInf (fun x => f x) < (α : EReal)) :
    let sublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.realSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    let strictSublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.strictRealSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    let domf : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) f
    affineSpan ℝ sublevel = affineSpan ℝ domf ∧
      affineSpan ℝ strictSublevel = affineSpan ℝ domf := by
  intro sublevel strictSublevel domf
  set s : Set (EuclideanSpace Real (Fin n)) :=
    {x | x ∈ euclideanRelativeInterior n domf ∧ f (x : Fin n → Real) < (α : EReal)} with hs
  have hsA : s ⊆ (affineSpan ℝ domf : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    exact subset_affineSpan ℝ domf ((euclideanRelativeInterior_subset_closure n domf).1 hx.1)
  have hsne : s.Nonempty := by
    obtain ⟨x, hxri, hxlt⟩ :=
      exists_lt_on_ri_effectiveDomain_of_iInf_lt (n := n) (f := f) hf hα
    refine ⟨x, ?_⟩
    exact ⟨by simpa [domf] using hxri, hxlt⟩
  have hsopen :
      IsOpen {x : affineSpan Real domf | (x : EuclideanSpace Real (Fin n)) ∈ s} := by
    simpa [domf, s] using
      (ri_domf_lt_open (n := n) (f := f) hf (α := α))
  have hspan_s : affineSpan Real s = affineSpan Real domf :=
    affineSpan_eq_of_nonempty_relOpen (affineSpan Real domf)
      (nonemptyA := hsne.mono hsA |>.to_subtype) hsA hsne hsopen
  have hs_sublevel : s ⊆ sublevel := by
    intro x hx
    exact le_of_lt hx.2
  have hs_strict : s ⊆ strictSublevel := by
    intro x hx
    exact hx.2
  have hαtop : (α : EReal) < ⊤ := EReal.coe_lt_top α
  have hsublevel_sub_domf : sublevel ⊆ domf := by
    intro x hx
    have hx_top : f (x : Fin n → Real) < (⊤ : EReal) := lt_of_le_of_lt hx hαtop
    have hx_dom :
        (x : Fin n → Real) ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
      have hx' :
          (x : Fin n → Real) ∈ (Set.univ : Set (Fin n → Real)) ∧
            f (x : Fin n → Real) < (⊤ : EReal) := by
        exact ⟨by simp, hx_top⟩
      simpa [effectiveDomain_eq] using hx'
    simpa [domf] using hx_dom
  have hstrict_sub_domf : strictSublevel ⊆ domf := by
    intro x hx
    have hx_top : f (x : Fin n → Real) < (⊤ : EReal) := lt_trans hx hαtop
    have hx_dom :
        (x : Fin n → Real) ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
      have hx' :
          (x : Fin n → Real) ∈ (Set.univ : Set (Fin n → Real)) ∧
            f (x : Fin n → Real) < (⊤ : EReal) := by
        exact ⟨by simp, hx_top⟩
      simpa [effectiveDomain_eq] using hx'
    simpa [domf] using hx_dom
  have hspan_sublevel : affineSpan Real sublevel = affineSpan Real domf := by
    have hspan_le : affineSpan Real domf ≤ affineSpan Real sublevel := by
      have hspan_le' : affineSpan Real s ≤ affineSpan Real sublevel :=
        affineSpan_mono Real hs_sublevel
      simpa [hspan_s] using hspan_le'
    have hspan_ge : affineSpan Real sublevel ≤ affineSpan Real domf :=
      affineSpan_mono Real hsublevel_sub_domf
    exact le_antisymm hspan_ge hspan_le
  have hspan_strict : affineSpan Real strictSublevel = affineSpan Real domf := by
    have hspan_le : affineSpan Real domf ≤ affineSpan Real strictSublevel := by
      have hspan_le' : affineSpan Real s ≤ affineSpan Real strictSublevel :=
        affineSpan_mono Real hs_strict
      simpa [hspan_s] using hspan_le'
    have hspan_ge : affineSpan Real strictSublevel ≤ affineSpan Real domf :=
      affineSpan_mono Real hstrict_sub_domf
    exact le_antisymm hspan_ge hspan_le
  exact ⟨hspan_sublevel, hspan_strict⟩

/-- Let `f` be a proper convex function, and let `α ∈ ℝ` with
`α > inf f`. The convex level sets `{x | f x ≤ α}` and `{x | f x < α}` have the same
closure and the same relative interior, namely `{x | (cl f) x ≤ α}` and
`{x ∈ ri (dom f) | f x < α}`. Furthermore, they have the same dimension as `dom f`. -/
theorem properConvexFunction_levelSets_same_closure_ri_dim {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    {α : Real} (hα : iInf (fun x => f x) < (α : EReal)) :
    let sublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.realSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    let strictSublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.strictRealSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    let domf : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) f
    closure sublevel =
        {x : EuclideanSpace Real (Fin n) |
          convexFunctionClosure f (x : Fin n → Real) ≤ (α : EReal)} ∧
      closure strictSublevel =
        {x : EuclideanSpace Real (Fin n) |
          convexFunctionClosure f (x : Fin n → Real) ≤ (α : EReal)} ∧
      euclideanRelativeInterior n sublevel =
        {x | x ∈ euclideanRelativeInterior n domf ∧
          f (x : Fin n → Real) < (α : EReal)} ∧
      euclideanRelativeInterior n strictSublevel =
        {x | x ∈ euclideanRelativeInterior n domf ∧
          f (x : Fin n → Real) < (α : EReal)} ∧
      Module.finrank Real (affineSpan Real sublevel).direction =
      Module.finrank Real (affineSpan Real domf).direction ∧
      Module.finrank Real (affineSpan Real strictSublevel).direction =
        Module.finrank Real (affineSpan Real domf).direction := by
  classical
  intro sublevel strictSublevel domf
  set C : Set (EuclideanSpace Real (Fin (n + 1))) :=
    euclideanEpigraph f with hC
  set zα : EuclideanSpace Real (Fin 1) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => α) with hzα
  set φ : EuclideanSpace Real (Fin (n + 1)) →ₗ[Real] EuclideanSpace Real (Fin 1) :=
    (LinearMap.snd (R := Real) (M := EuclideanSpace Real (Fin n))
          (M₂ := EuclideanSpace Real (Fin 1))).comp
      (appendAffineEquiv n 1).symm.linear.toLinearMap with hφ
  set M : AffineSubspace Real (EuclideanSpace Real (Fin (n + 1))) :=
    AffineSubspace.mk' (appendAffineEquiv n 1 (0, zα)) (LinearMap.ker φ) with hM
  set g : EuclideanSpace Real (Fin n) → EuclideanSpace Real (Fin (n + 1)) :=
    fun x =>
      appendAffineEquiv n 1
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real), zα) with hg
  have hconv : ConvexFunction f := by
    simpa [ConvexFunction] using hf.1
  have hbot : ∀ x : Fin n → Real, f x ≠ (⊥ : EReal) := by
    intro x
    exact hf.2.2 x (by simp)
  have hCconv : Convex ℝ C := by
    rw [hC, euclideanEpigraph]
    exact convex_embedded_epigraph hconv
  have hMne : ((M : Set _) ∩ euclideanRelativeInterior (n + 1) C).Nonempty := by
    simpa [hC, hzα, hφ, hM] using
      (levelSets_plane_meets_riEpigraph (n := n) (f := f) hf hα)
  have hpre :
      closure sublevel = g ⁻¹' ((M : Set _) ∩ closure C) ∧
        euclideanRelativeInterior n sublevel =
          g ⁻¹' ((M : Set _) ∩ euclideanRelativeInterior (n + 1) C) := by
    simpa [sublevel, hC, hzα, hφ, hM, hg] using
      (levelSets_horizontal_slice_preimage_closure_ri (n := n) (f := f) (α := α) hCconv hMne)
  have hg_mem_M : ∀ x, g x ∈ (M : Set _) := by
    intro x
    set y : EuclideanSpace Real (Fin n) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real)
    have hy : appendAffineEquiv n 1 (y, zα) ∈ (M : Set _) := by
      simpa [hM, hzα, hφ] using
        (appendAffineEquiv_mem_horizontal_plane (n := n) (α := α) (y := y))
    simpa [hg, y] using hy
  set Ccl : Set (EuclideanSpace Real (Fin (n + 1))) :=
    euclideanEpigraph (convexFunctionClosure f) with hCcl
  have hcl_C : closure C = Ccl := by
    simpa [hC, hCcl] using
      (closure_embedded_epigraph_eq_convexFunctionClosure (n := n) (f := f) hbot)
  have hpre_cl' :
      g ⁻¹' ((M : Set _) ∩ closure C) =
        {x : EuclideanSpace Real (Fin n) |
          convexFunctionClosure f (x : Fin n → Real) ≤ (α : EReal)} := by
    ext x
    change g x ∈ (M : Set _) ∩ closure C ↔ _
    rw [hcl_C, Set.mem_inter_iff, and_iff_right (hg_mem_M x)]
    exact mem_euclidean_epigraph_iff (f := convexFunctionClosure f) (x : Fin n → Real) α
  have hcl_sublevel :
      closure sublevel =
        {x : EuclideanSpace Real (Fin n) |
          convexFunctionClosure f (x : Fin n → Real) ≤ (α : EReal)} := by
    calc
      closure sublevel = g ⁻¹' ((M : Set _) ∩ closure C) := hpre.1
      _ = _ := hpre_cl'
  have hsubset_closure : sublevel ⊆ closure strictSublevel := by
    simpa [sublevel, strictSublevel] using
      (sublevel_subset_closure_strictSublevel (n := n) (f := f) hf hα)
  have hstrict_sub : strictSublevel ⊆ sublevel := by
    intro x hx
    have hx' : f (x : Fin n → Real) < (α : EReal) := by
      simpa [strictSublevel] using hx
    have hxle : f (x : Fin n → Real) ≤ (α : EReal) := le_of_lt hx'
    simpa [sublevel] using hxle
  have hcl_sublevel_le : closure sublevel ⊆ closure strictSublevel :=
    closure_minimal hsubset_closure isClosed_closure
  have hcl_strict_le : closure strictSublevel ⊆ closure sublevel :=
    closure_mono hstrict_sub
  have hcl_eq : closure strictSublevel = closure sublevel :=
    le_antisymm hcl_strict_le hcl_sublevel_le
  have hcl_strict :
      closure strictSublevel =
        {x : EuclideanSpace Real (Fin n) |
          convexFunctionClosure f (x : Fin n → Real) ≤ (α : EReal)} := by
    calc
      closure strictSublevel = closure sublevel := hcl_eq
      _ = _ := hcl_sublevel
  have hri_sublevel :
      euclideanRelativeInterior n sublevel =
        {x : EuclideanSpace Real (Fin n) |
          x ∈ euclideanRelativeInterior n domf ∧ f (x : Fin n → Real) < (α : EReal)} := by
    ext x; constructor
    · intro hx
      have hx' :
          x ∈ g ⁻¹' ((M : Set _) ∩ euclideanRelativeInterior (n + 1) C) := by
        simpa [hpre.2] using hx
      have hxriC : g x ∈ euclideanRelativeInterior (n + 1) C := hx'.2
      have hxriE :
          appendAffineEquiv n 1
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real), zα) ∈
            riEpigraph f := by
        simpa [riEpigraph, euclideanEpigraph, hC, hg, hzα] using hxriC
      have hiff :=
        (riEpigraph_mem_iff (n := n) (f := f) hconv (x := (x : Fin n → Real)) (μ := α))
      rcases (hiff).1 hxriE with ⟨hxri, hxlt, _⟩
      have hxri' : x ∈ euclideanRelativeInterior n domf := by
        simpa using hxri
      exact ⟨hxri', hxlt⟩
    · intro hx
      have hxri : x ∈ euclideanRelativeInterior n domf := hx.1
      have hxlt : f (x : Fin n → Real) < (α : EReal) := hx.2
      have hxri' :
          (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real) ∈
            euclideanRelativeInterior n domf := by
        simpa using hxri
      have hiff :=
        (riEpigraph_mem_iff (n := n) (f := f) hconv (x := (x : Fin n → Real)) (μ := α))
      have hxriE :
          appendAffineEquiv n 1
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real), zα) ∈
            riEpigraph f := by
        exact (hiff).2 ⟨hxri', hxlt, EReal.coe_lt_top α⟩
      have hxriC : g x ∈ euclideanRelativeInterior (n + 1) C := by
        simpa [riEpigraph, euclideanEpigraph, hC, hg, hzα] using hxriE
      have hxpre :
          x ∈ g ⁻¹' ((M : Set _) ∩ euclideanRelativeInterior (n + 1) C) := by
        exact ⟨hg_mem_M x, hxriC⟩
      simpa [hpre.2] using hxpre
  have hconv_strict : Convex ℝ strictSublevel := by
    let A : EuclideanSpace Real (Fin n) →ₗ[Real] (Fin n → Real) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap
    have hconv' : Convex ℝ {x : Fin n → Real | f x < (α : EReal)} :=
      convex_sublevel_lt_real_of_convexFunction (f := f) hconv α
    simpa [A, strictSublevel] using! hconv'.linear_preimage A
  have hconv_sublevel : Convex ℝ sublevel := by
    let A : EuclideanSpace Real (Fin n) →ₗ[Real] (Fin n → Real) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap
    have hconv_family :
        ∀ β : {β : Real // (α : EReal) < β},
          Convex ℝ {x : EuclideanSpace Real (Fin n) | f (x : Fin n → Real) < (β : EReal)} := by
      intro β
      have hconv' :
          Convex ℝ {x : Fin n → Real | f x < (β : EReal)} :=
        convex_sublevel_lt_real_of_convexFunction (f := f) hconv (β : Real)
      simpa [A] using! hconv'.linear_preimage A
    have hconv_iInter :
        Convex ℝ
          (⋂ β : {β : Real // (α : EReal) < β},
            {x : EuclideanSpace Real (Fin n) | f (x : Fin n → Real) < (β : EReal)}) :=
      convex_iInter hconv_family
    have hsublevel_eq :
        sublevel =
          ⋂ β : {β : Real // (α : EReal) < β},
            {x : EuclideanSpace Real (Fin n) | f (x : Fin n → Real) < (β : EReal)} := by
      have hsublevel_eq' :
          {x : Fin n → Real | f x ≤ (α : EReal)} =
            ⋂ β : {β : Real // (α : EReal) < β}, {x : Fin n → Real | f x < (β : EReal)} :=
        sublevel_le_eq_iInter_lt_real (f := f) (α := (α : EReal))
      have hpre :=
        congrArg (fun s => (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹' s)
          hsublevel_eq'
      change {x : EuclideanSpace Real (Fin n) | f (x : Fin n → Real) ≤ (α : EReal)} = _
      simpa [Set.preimage_iInter] using hpre
    simpa [hsublevel_eq] using hconv_iInter
  have hri_eq :
      euclideanRelativeInterior n strictSublevel =
        euclideanRelativeInterior n sublevel := by
    exact
      euclideanRelativeInterior_eq_of_closure_eq n strictSublevel sublevel
        hconv_strict hconv_sublevel hcl_eq
  have hri_strict :
      euclideanRelativeInterior n strictSublevel =
        {x : EuclideanSpace Real (Fin n) |
          x ∈ euclideanRelativeInterior n domf ∧ f (x : Fin n → Real) < (α : EReal)} := by
    simpa [hri_sublevel] using hri_eq
  obtain ⟨hspan_sublevel, hspan_strict⟩ :=
    properConvexFunction_sublevel_affineSpan_eq hf hα
  have hfinrank_sublevel :
      Module.finrank Real (affineSpan Real sublevel).direction =
        Module.finrank Real (affineSpan Real domf).direction := by
    rw [hspan_sublevel]
  have hfinrank_strict :
      Module.finrank Real (affineSpan Real strictSublevel).direction =
        Module.finrank Real (affineSpan Real domf).direction := by
    rw [hspan_strict]
  exact ⟨hcl_sublevel, hcl_strict, hri_sublevel, hri_strict, hfinrank_sublevel, hfinrank_strict⟩

/-- The closure of the constant-zero function has a nonempty weak sublevel at zero. -/
private lemma rhs_nonempty_via_closure_le_self {n : Nat} :
    ∃ x : EuclideanSpace Real (Fin n),
      convexFunctionClosure (fun _ : (Fin n → Real) => (0 : EReal)) (x : Fin n → Real) ≤
        (0 : EReal) := by
  refine ⟨0, ?_⟩
  have hle := convexFunctionClosure_le_self (f := fun _ : (Fin n → Real) => (0 : EReal))
  simpa using (hle (0 : Fin n → Real))

/-- For a proper convex function, the joint closure and relative-interior
formulas for weak and strict sublevels can fail at a threshold equal to the infimum. -/
theorem properConvex_sublevel_formulas_fail_at_inf :
    ∃ (n : Nat) (f : (Fin n → Real) → EReal) (α : Real),
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f ∧
      (α : EReal) = iInf (fun x => f x) ∧
      let sublevel : Set (EuclideanSpace Real (Fin n)) :=
        _root_.realSublevelSet
          (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
      let strictSublevel : Set (EuclideanSpace Real (Fin n)) :=
        _root_.strictRealSublevelSet
          (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
      let domf : Set (EuclideanSpace Real (Fin n)) :=
        (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f
      ¬(closure sublevel =
            {x : EuclideanSpace Real (Fin n) |
              convexFunctionClosure f (x : Fin n → Real) ≤ (α : EReal)} ∧
        closure strictSublevel =
            {x : EuclideanSpace Real (Fin n) |
              convexFunctionClosure f (x : Fin n → Real) ≤ (α : EReal)} ∧
        euclideanRelativeInterior n sublevel =
            {x | x ∈ euclideanRelativeInterior n domf ∧
              f (x : Fin n → Real) < (α : EReal)} ∧
        euclideanRelativeInterior n strictSublevel =
            {x | x ∈ euclideanRelativeInterior n domf ∧
              f (x : Fin n → Real) < (α : EReal)}) := by
  classical
  refine ⟨1, (fun _ : (Fin 1 → Real) => (0 : EReal)), 0, ?_⟩
  refine ⟨properConvexFunctionOn_const (n := 1) 0, ?_, ?_⟩
  · simp
  · dsimp
    intro h
    rcases h with ⟨-, hstrict, -, -⟩
    change closure ({x : EuclideanSpace Real (Fin 1) | (0 : EReal) < ((0 : ℝ) : EReal)}) =
      _ at hstrict
    rcases rhs_nonempty_via_closure_le_self (n := 1) with ⟨x, hx⟩
    have hstrict' :
        closure ({x : EuclideanSpace Real (Fin 1) | (0 : EReal) < (0 : EReal)}) =
          {x : EuclideanSpace Real (Fin 1) |
            convexFunctionClosure (fun _ : (Fin 1 → Real) => (0 : EReal)) (x : Fin 1 → Real) ≤
              (0 : EReal)} := by
      simpa using hstrict
    have hx' :
        x ∈ closure ({x : EuclideanSpace Real (Fin 1) | (0 : EReal) < (0 : EReal)}) := by
      have hxset :
          x ∈
            {x : EuclideanSpace Real (Fin 1) |
              convexFunctionClosure (fun _ : (Fin 1 → Real) => (0 : EReal))
                  (x : Fin 1 → Real) ≤
                (0 : EReal)} := by
        simpa using hx
      rw [hstrict']
      exact hxset
    have hclosure_empty :
        closure ({x : EuclideanSpace Real (Fin 1) | (0 : EReal) < (0 : EReal)}) =
          (∅ : Set (EuclideanSpace Real (Fin 1))) := by
      simp
    have : x ∈ (∅ : Set (EuclideanSpace Real (Fin 1))) := by
      rw [hclosure_empty] at hx'
      exact hx'
    exact (Set.notMem_empty x) this

/-- If `α < ⊤`, the strict sublevel already lies in the effective domain. -/
private lemma strictSublevel_eq_domf_inter_of_lt_top {n : Nat} {f : (Fin n → Real) → EReal} {α : Real}
    (hαtop : (α : EReal) < ⊤) :
    {x : EuclideanSpace Real (Fin n) | f (x : Fin n → Real) < (α : EReal)} =
      {x : EuclideanSpace Real (Fin n) |
        x ∈ (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f ∧
        f (x : Fin n → Real) < (α : EReal)} := by
  ext x; constructor
  · intro hx
    have hx_top : f (x : Fin n → Real) < (⊤ : EReal) := lt_trans hx hαtop
    have hx_dom :
        (x : Fin n → Real) ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
      have hx' :
          (x : Fin n → Real) ∈ (Set.univ : Set (Fin n → Real)) ∧
            f (x : Fin n → Real) < (⊤ : EReal) := by
        exact ⟨by simp, hx_top⟩
      simpa [effectiveDomain_eq] using hx'
    have hx_dom' :
        x ∈ (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
      simpa using hx_dom
    exact ⟨hx_dom', hx⟩
  · intro hx
    exact hx.2

/-- For a closed proper convex function with relatively open effective domain, at a
real threshold strictly above the infimum, the relative interior of the weak sublevel
is the strict sublevel, and the closure of the strict sublevel is the weak sublevel. -/
theorem closedProperConvex_sublevel_ri_and_closure {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hfclosed : ERealFunction.ClosedConvexFunction f)
    (hfproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (hopen :
      euclideanRelativelyOpen n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    {α : Real} (hαinf : iInf (fun x => f x) < (α : EReal))
    (hαtop : (α : EReal) < ⊤) :
    let sublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.realSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    let strictSublevel : Set (EuclideanSpace Real (Fin n)) :=
      _root_.strictRealSublevelSet
        (fun x : EuclideanSpace Real (Fin n) => f (x : Fin n → Real)) α
    euclideanRelativeInterior n sublevel = strictSublevel ∧
      closure strictSublevel = sublevel := by
  intro sublevel strictSublevel
  have hmain := properConvexFunction_levelSets_same_closure_ri_dim hfproper hαinf
  have hri : euclideanRelativeInterior n sublevel =
      {x : EuclideanSpace Real (Fin n) |
        x ∈ (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f ∧
        f (x : Fin n → Real) < (α : EReal)} := by
    have hriDom : euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f) =
        (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f := hopen
    simpa only [hriDom] using hmain.2.2.1
  have hbot : ∀ x, f x ≠ (⊥ : EReal) := fun x => hfproper.2.2 x (Set.mem_univ x)
  refine ⟨hri.trans (strictSublevel_eq_domf_inter_of_lt_top hαtop).symm, ?_⟩
  have hclosure := hmain.2.1
  rw [convexFunctionClosure_eq_of_closedConvexFunction hfclosed hbot] at hclosure
  exact hclosure

/-- Above the infimum of a proper convex function on a finite real coordinate space,
the closure of its sublevel set equals the sublevel set of its convex-function closure. -/
theorem ERealConvex.closure_sublevel_eq_sublevel_closure {n : Nat}
    {h : (Fin n → ℝ) → EReal}
    (hh : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h)
    {α : ℝ} (hInf : iInf (fun x => h x) < (α : EReal)) :
    closure {xStar : Fin n → ℝ | h xStar ≤ (α : EReal)} =
      {xStar : Fin n → ℝ | convexFunctionClosure h xStar ≤ (α : EReal)} := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  let A : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | h (x : Fin n → ℝ) ≤ (α : EReal)}
  let B : Set (EuclideanSpace ℝ (Fin n)) :=
    {x | convexFunctionClosure h (x : Fin n → ℝ) ≤ (α : EReal)}
  have hEq : closure A = B := (properConvexFunction_levelSets_same_closure_ri_dim hh hInf).1
  have hA : e '' A = {x : Fin n → ℝ | h x ≤ (α : EReal)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  have hB : e '' B = {x : Fin n → ℝ | convexFunctionClosure h x ≤ (α : EReal)} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  rw [← hA, ← hB, ← e.image_closure, hEq]
