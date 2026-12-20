/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
public import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Analysis.Convex.IntrinsicInterior
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Convex closure as a segment limit

Starting at a relative-interior point of the effective domain, the limit of
a convex function along the segment toward an endpoint equals the convex
closure at that endpoint. A proper function permits any endpoint. An improper
function requires the endpoint to lie in the closure of the effective domain.

For a closed proper convex function, the segment may start anywhere in the
effective domain, and the limit equals the function value at the endpoint.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 7.
-/

open scoped Topology

/-- The segment map tends to its endpoint as `t → 1`. -/
private lemma tendsto_segment_to_y {n : Nat} (x y : EuclideanSpace Real (Fin n)) :
    Filter.Tendsto (fun t : Real => (1 - t) • x + t • y) (𝓝 (1 : Real)) (𝓝 y) := by
  have h := (AffineMap.lineMap_continuous (p := x) (q := y)).tendsto (1 : ℝ)
  change Filter.Tendsto (fun t : ℝ => AffineMap.lineMap x y t) (𝓝 (1 : ℝ)) (𝓝 _) at h
  rw [AffineMap.lineMap_apply_one] at h
  simpa only [AffineMap.lineMap_apply_module] using h

/-- For a proper convex function, the liminf along a segment bounds its convex closure at
the endpoint from below. -/
private lemma liminf_along_segment_ge_closure {n : Nat} {f : (Fin n → Real) → EReal}
    {x y : EuclideanSpace Real (Fin n)}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    convexFunctionClosure f y ≤
      Filter.liminf (fun t : Real => f ((1 - t) • x + t • y))
        (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) := by
  have hbot : ∀ z, f z ≠ (⊥ : EReal) := fun z => hf.2.2 z (Set.mem_univ z)
  have hliminf_y := (epigraph_convexFunctionClosure_eq_closure_epigraph f hbot).2 y.ofLp
  let path : ℝ → (Fin n → ℝ) :=
    fun t => ((1 - t) • x + t • y : EuclideanSpace ℝ (Fin n)).ofLp
  have hpath : Filter.Tendsto path (𝓝[<] (1 : ℝ)) (𝓝 y.ofLp) :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).continuous.tendsto y |>.comp
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_segment_to_y x y))
  have hbound : (𝓝 y.ofLp).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩
  have hbound_map : (Filter.map path (𝓝[<] (1 : ℝ))).IsCoboundedUnder (· ≥ ·) f :=
    Filter.isCoboundedUnder_ge_of_le _ (x := ⊤) (fun _ => le_top)
  have hliminf_map := Filter.liminf_le_liminf_of_le hpath (hf := hbound_map) (hg := hbound)
  rw [← Filter.liminf_comp] at hliminf_map
  exact hliminf_y.le.trans hliminf_map

/-- For a proper convex function and a start point in the relative interior of its effective
domain, any real height above or equal to the convex closure at the endpoint bounds the
limsup along the segment. -/
private lemma limsup_along_segment_le_beta {n : Nat} {f : (Fin n → Real) → EReal}
    {x y : EuclideanSpace Real (Fin n)}
    (hx :
      x ∈ euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f))
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) {β : Real}
    (hβ : convexFunctionClosure f y ≤ (β : EReal)) :
    Filter.limsup (fun t : Real => f ((1 - t) • x + t • y))
        (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) ≤ (β : EReal) := by
  classical
  set C :
      Set (EuclideanSpace Real (Fin (n + 1))) :=
    (appendAffineEquiv n 1) ''
      ((fun p : (Fin n → Real) × Real =>
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1,
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
              (fun _ : Fin 1 => p.2))) ''
        epigraph (S := (Set.univ : Set (Fin n → Real))) f) with hC
  have hconv : ConvexFunction f := by
    simpa [ConvexFunction] using hf.1
  have hconv_C : Convex ℝ C := by
    simpa [hC] using (convex_embedded_epigraph (n := n) (f := f) hconv)
  have hbot : ∀ x, f x ≠ (⊥ : EReal) := by
    intro x
    exact hf.2.2 x (by simp)
  have hcl_epi :
      epigraph (S := (Set.univ : Set (Fin n → Real))) (convexFunctionClosure f) =
        closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) :=
    (epigraph_convexFunctionClosure_eq_closure_epigraph (f := f) hbot).1
  have hy_closure :
      ((y : Fin n → Real), β) ∈
        closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
    have hy_epi :
        ((y : Fin n → Real), β) ∈
          epigraph (S := (Set.univ : Set (Fin n → Real))) (convexFunctionClosure f) :=
      (mem_epigraph_univ_iff (f := convexFunctionClosure f)).2 hβ
    simpa [hcl_epi] using hy_epi
  let g : (Fin n → Real) × Real →
      (EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1)) :=
    fun p =>
      ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1,
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
          (fun _ : Fin 1 => p.2))
  let h : (Fin n → Real) × Real → EuclideanSpace Real (Fin (n + 1)) :=
    fun p => appendAffineEquiv n 1 (g p)
  have hcont_g1 :
      Continuous (fun p : (Fin n → Real) × Real =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm p.1) := by
    simpa using!
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.continuous.comp continuous_fst
  have hcont_fun1 : Continuous (fun r : Real => (fun _ : Fin 1 => r)) := by
    refine continuous_pi ?_
    intro i
    simpa using! (continuous_id : Continuous fun r : Real => r)
  have hcont_g2 :
      Continuous (fun p : (Fin n → Real) × Real =>
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => p.2)) := by
    have hcont_fun' :
        Continuous (fun p : (Fin n → Real) × Real => (fun _ : Fin 1 => p.2)) :=
      hcont_fun1.comp continuous_snd
    simpa using!
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm.continuous.comp hcont_fun'
  have hcont_g : Continuous g := hcont_g1.prodMk hcont_g2
  have hcont_append :
      Continuous
        (fun q : EuclideanSpace Real (Fin n) × EuclideanSpace Real (Fin 1) =>
          appendAffineEquiv n 1 q) := by
    simpa using (AffineEquiv.continuous_of_finiteDimensional (f := appendAffineEquiv n 1))
  have hcont_h : Continuous h := hcont_append.comp hcont_g
  have hyC :
      h ((y : Fin n → Real), β) ∈ closure C := by
    have hy_image : h ((y : Fin n → Real), β) ∈ h '' closure
        (epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
      exact ⟨((y : Fin n → Real), β), hy_closure, rfl⟩
    have hy_closure_image :
        h ((y : Fin n → Real), β) ∈
          closure (h '' epigraph (S := (Set.univ : Set (Fin n → Real))) f) :=
      (image_closure_subset_closure_image hcont_h) hy_image
    simpa [h, g, hC, Set.image_image] using hy_closure_image
  have hxfinite :
      f x ≠ (⊥ : EReal) ∧ f x ≠ (⊤ : EReal) :=
    (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite Set.univ f).mp hf |>.2.2 x
      ((euclideanRelativeInterior_subset_closure n _).1 hx)
  have hx_top : f x < (⊤ : EReal) := (lt_top_iff_ne_top).2 hxfinite.2
  rcases EReal.exists_between_coe_real hx_top with ⟨α, hfxα, hαtop⟩
  set p_xα : EuclideanSpace Real (Fin (n + 1)) :=
    appendAffineEquiv n 1
      ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real),
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
          (fun _ : Fin 1 => α)) with hp_xα
  set p_yβ : EuclideanSpace Real (Fin (n + 1)) :=
    appendAffineEquiv n 1
      ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (y : Fin n → Real),
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
          (fun _ : Fin 1 => β)) with hp_yβ
  have hri_xα : p_xα ∈ riEpigraph f := by
    have hxri' :
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real) ∈
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
      simpa using hx
    have hxmem :
        (appendAffineEquiv n 1)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real),
              (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                (fun _ : Fin 1 => α)) ∈ riEpigraph f := by
      exact (riEpigraph_mem_iff (n := n) (f := f) hconv (x : Fin n → Real) α).2
        ⟨hxri', hfxα, hαtop⟩
    simpa [hp_xα] using hxmem
  have hyC' : p_yβ ∈ closure C := by
    simpa [hp_yβ, h, g] using hyC
  have hineq :
      ∀ t, 0 ≤ t → t < (1 : Real) →
        f ((1 - t) • x + t • y) < (((1 - t) * α + t * β : Real) : EReal) := by
    intro t ht0 ht1
    have hri_xα' : p_xα ∈ euclideanRelativeInterior (n + 1) C := by
      simpa [riEpigraph, hC, hp_xα] using hri_xα
    have hri_comb :
        (1 - t) • p_xα + t • p_yβ ∈ euclideanRelativeInterior (n + 1) C := by
      rw [euclideanRelativeInterior_eq_intrinsicInterior] at hri_xα' ⊢
      have hs : 1 - (1 - t) = t := by ring
      simpa only [hs] using
        hconv_C.combo_intrinsicInterior_closure_mem_intrinsicInterior hri_xα' hyC'
          (sub_pos.mpr ht1) (sub_le_self 1 ht0)
    have hri_comb' : (1 - t) • p_xα + t • p_yβ ∈ riEpigraph f := by
      simpa [riEpigraph, hC] using hri_comb
    have hcomb_repr :
        (appendAffineEquiv n 1)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
                ((1 - t) • (x : Fin n → Real) + t • (y : Fin n → Real)),
              (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                (fun _ : Fin 1 => (1 - t) * α + t * β)) =
          (1 - t) • p_xα + t • p_yβ := by
      have hline :=
        (AffineEquiv.apply_lineMap (appendAffineEquiv n 1)
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (x : Fin n → Real),
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
              (fun _ : Fin 1 => α))
          ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm (y : Fin n → Real),
            (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
              (fun _ : Fin 1 => β)) t)
      simpa [hp_xα, hp_yβ, AffineMap.lineMap_apply_module, map_add, map_smul] using! hline
    have hri_repr :
        (appendAffineEquiv n 1)
            ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
                ((1 - t) • (x : Fin n → Real) + t • (y : Fin n → Real)),
              (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm
                (fun _ : Fin 1 => (1 - t) * α + t * β)) ∈ riEpigraph f := by
      rw [hcomb_repr]
      exact hri_comb'
    have hineq' :
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm
              ((1 - t) • (x : Fin n → Real) + t • (y : Fin n → Real)) ∈
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → Real)) f) ∧
          f ((1 - t) • (x : Fin n → Real) + t • (y : Fin n → Real)) <
            (((1 - t) * α + t * β : Real) : EReal) ∧
          (((1 - t) * α + t * β : Real) : EReal) < ⊤ :=
      (riEpigraph_mem_iff (n := n) (f := f) hconv
          ((1 - t) • (x : Fin n → Real) + t • (y : Fin n → Real))
          ((1 - t) * α + t * β)).1 hri_repr
    exact hineq'.2.1
  have hpos' : ∀ᶠ t in 𝓝 (1 : Real), 0 < t := by
    simpa using! (Ioi_mem_nhds (a := (0 : Real)) (b := (1 : Real)) (by linarith))
  have hpos : ∀ᶠ t in nhdsWithin (1 : Real) (Set.Iio (1 : Real)), 0 ≤ t := by
    exact (eventually_nhdsWithin_of_eventually_nhds hpos').mono (fun _ ht => le_of_lt ht)
  have hlt : ∀ᶠ t in nhdsWithin (1 : Real) (Set.Iio (1 : Real)), t < (1 : Real) := by
    exact eventually_nhdsWithin_of_forall (s := Set.Iio (1 : Real)) (a := (1 : Real))
      (fun t ht => ht)
  have h_eventually :
      ∀ᶠ t in nhdsWithin (1 : Real) (Set.Iio (1 : Real)),
        f ((1 - t) • x + t • y) ≤ (((1 - t) * α + t * β : Real) : EReal) := by
    refine (hpos.and hlt).mono ?_
    intro t ht
    exact le_of_lt (hineq t ht.1 ht.2)
  have hlimsup_le :
      Filter.limsup (fun t : Real => f ((1 - t) • x + t • y))
          (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) ≤
        Filter.limsup (fun t : Real =>
            (((1 - t) * α + t * β : Real) : EReal))
          (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) :=
    Filter.limsup_le_limsup h_eventually
  have h_tendsto_real :
      Filter.Tendsto (fun t : ℝ => (1 - t) * α + t * β)
        (𝓝[<] (1 : ℝ)) (𝓝 β) := by
    have h := (AffineMap.lineMap_continuous (p := α) (q := β)).tendsto (1 : ℝ)
    change Filter.Tendsto (fun t : ℝ => AffineMap.lineMap α β t) (𝓝 (1 : ℝ)) (𝓝 _) at h
    rw [AffineMap.lineMap_apply_one] at h
    simpa only [AffineMap.lineMap_apply_ring] using h.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
  have h_tendsto_ereal :
      Filter.Tendsto (fun t : Real =>
          (((1 - t) * α + t * β : Real) : EReal))
        (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) (𝓝 (β : EReal)) := by
    exact (EReal.tendsto_coe.2 h_tendsto_real)
  have hlimsup_eq :
      Filter.limsup (fun t : Real =>
            (((1 - t) * α + t * β : Real) : EReal))
        (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) = (β : EReal) :=
    Filter.Tendsto.limsup_eq h_tendsto_ereal
  calc
    Filter.limsup (fun t : Real => f ((1 - t) • x + t • y))
        (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) ≤
      Filter.limsup (fun t : Real =>
          (((1 - t) * α + t * β : Real) : EReal))
        (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) := hlimsup_le
    _ = (β : EReal) := hlimsup_eq

/-- From a point in the relative interior of the effective domain, the left-hand segment limit
at `y` equals the convex closure at `y`. This holds for every `y` if the function is proper,
and for `y` in the closure of the effective domain if it is improper. -/
public theorem convexFunctionClosure_eq_limit_along_segment {n : Nat}
    {f : (Fin n → Real) → EReal} {x : EuclideanSpace Real (Fin n)}
    (hx :
      x ∈ euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    (ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f →
        ∀ y : EuclideanSpace Real (Fin n),
          Filter.Tendsto
            (fun t : Real => f ((1 - t) • x + t • y))
            (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
            (𝓝 (convexFunctionClosure f y))) ∧
    (ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f →
        ∀ y : EuclideanSpace Real (Fin n),
          y ∈ closure
              ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → Real)) f) →
            Filter.Tendsto
              (fun t : Real => f ((1 - t) • x + t • y))
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
              (𝓝 (convexFunctionClosure f y))) := by
  constructor
  · intro hf y
    have hliminf :
        convexFunctionClosure f y ≤
          Filter.liminf (fun t : Real => f ((1 - t) • x + t • y))
            (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) :=
      liminf_along_segment_ge_closure (f := f) (x := x) (y := y) hf
    have hproper_cl :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f) :=
      (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := f) hf).1.2
    have hbot_ne : convexFunctionClosure f y ≠ (⊥ : EReal) :=
      hproper_cl.2.2 y (by simp)
    cases hcy : convexFunctionClosure f y using EReal.rec with
    | bot =>
        exact (hbot_ne hcy).elim
    | top =>
        have hlimsup :
            Filter.limsup (fun t : Real => f ((1 - t) • x + t • y))
                (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) ≤ (⊤ : EReal) :=
          le_top
        have hliminf' :
            (⊤ : EReal) ≤
              Filter.liminf (fun t : Real => f ((1 - t) • x + t • y))
                (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) := by
          simpa [hcy] using hliminf
        simpa [hcy] using
          (tendsto_of_le_liminf_of_limsup_le hliminf' hlimsup)
    | coe r =>
        have hlimsup :
            Filter.limsup (fun t : Real => f ((1 - t) • x + t • y))
                (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) ≤ (r : EReal) := by
          have hβ : convexFunctionClosure f y ≤ (r : EReal) := by
            simp [hcy]
          exact limsup_along_segment_le_beta (f := f) (x := x) (y := y) hx hf hβ
        have hliminf' :
            (r : EReal) ≤
              Filter.liminf (fun t : Real => f ((1 - t) • x + t • y))
                (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) := by
          simpa [hcy] using hliminf
        simpa [hcy] using
          (tendsto_of_le_liminf_of_limsup_le hliminf' hlimsup)
  · intro hf y hy
    have hbot_x :
        f x = (⊥ : EReal) :=
      improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain (f := f) hf x hx
    have hcl :
        convexFunctionClosure f = (fun _ => (⊥ : EReal)) :=
      convexFunctionClosure_eq_bot_of_exists_bot (f := f) ⟨x, hbot_x⟩
    have hconv_dom :
        Convex ℝ (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
      effectiveDomain_convex (S := Set.univ) (f := f) hf.1
    let A : EuclideanSpace Real (Fin n) →ₗ[Real] (Fin n → Real) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap
    have hconv_pre :
        Convex ℝ
          (A ⁻¹' effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
      hconv_dom.linear_preimage A
    have h_eventually :
        ∀ᶠ t in nhdsWithin (1 : Real) (Set.Iio (1 : Real)),
          f ((1 - t) • x + t • y) = (⊥ : EReal) := by
      have hpos' : ∀ᶠ t in 𝓝 (1 : Real), 0 < t := by
        simpa using! (Ioi_mem_nhds (a := (0 : Real)) (b := (1 : Real)) (by linarith))
      have hpos :
          ∀ᶠ t in nhdsWithin (1 : Real) (Set.Iio (1 : Real)), 0 ≤ t := by
        exact (eventually_nhdsWithin_of_eventually_nhds hpos').mono (fun _ ht => le_of_lt ht)
      have hlt :
          ∀ᶠ t in nhdsWithin (1 : Real) (Set.Iio (1 : Real)), t < (1 : Real) := by
        exact eventually_nhdsWithin_of_forall (s := Set.Iio (1 : Real)) (a := (1 : Real))
          (fun t ht => ht)
      refine (hpos.and hlt).mono ?_
      intro t ht
      have hxri' :
          (1 - t) • x + t • y ∈
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
        have hxri :
            x ∈
              euclideanRelativeInterior n
                (A ⁻¹' effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
          simpa [A, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hx
        have hycl :
            y ∈ closure
                (A ⁻¹' effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
          simpa [A, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hy
        have hxri' :
            (1 - t) • x + t • y ∈
              euclideanRelativeInterior n
                (A ⁻¹' effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
          rw [euclideanRelativeInterior_eq_intrinsicInterior] at hxri ⊢
          have hs : 1 - (1 - t) = t := by ring
          simpa only [hs] using
            hconv_pre.combo_intrinsicInterior_closure_mem_intrinsicInterior hxri hycl
              (sub_pos.mpr ht.2) (sub_le_self 1 ht.1)
        simpa [A, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using hxri'
      simpa using
        improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain (f := f) hf _ hxri'
    have hconst :
        Filter.Tendsto (fun _ : Real => (⊥ : EReal))
          (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) (𝓝 (⊥ : EReal)) :=
      tendsto_const_nhds
    have h_tendsto :
        Filter.Tendsto (fun t : Real => f ((1 - t) • x + t • y))
          (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) (𝓝 (⊥ : EReal)) :=
      hconst.congr' (by
        have h_eventually' :
            (fun t : Real => f ((1 - t) • x + t • y)) =ᶠ[nhdsWithin (1 : Real) (Set.Iio (1 : Real))]
              fun _ => (⊥ : EReal) := by
          simpa using! h_eventually
        simpa using h_eventually'.symm)
    simpa [hcl] using h_tendsto

/-- For a closed proper convex function, the left-hand segment limit to any target `y` from
a point in the effective domain is `f y`. -/
public theorem closedProperConvexFunction_eq_limit_along_segment {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hfclosed : ERealFunction.ClosedConvexFunction f)
    (hfproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    {x : EuclideanSpace Real (Fin n)}
    (hx :
      x ∈
        (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    ∀ y : EuclideanSpace Real (Fin n),
      Filter.Tendsto
        (fun t : Real => f ((1 - t) • x + t • y))
        (nhdsWithin (1 : Real) (Set.Iio (1 : Real)))
        (𝓝 (f y)) := by
  intro y
  have hliminf_y :
      f y ≤ Filter.liminf (fun z : Fin n → Real => f z) (𝓝 (y : Fin n → Real)) :=
    lowerSemicontinuous_le_liminf_of_le (f := f) (g := f) hfclosed.2 le_rfl y
  let path : ℝ → (Fin n → ℝ) :=
    fun t => ((1 - t) • x + t • y : EuclideanSpace ℝ (Fin n)).ofLp
  have hpath : Filter.Tendsto path (𝓝[<] (1 : ℝ)) (𝓝 y.ofLp) :=
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin n)).continuous.tendsto y |>.comp
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_segment_to_y x y))
  have hbound : (𝓝 y.ofLp).IsBoundedUnder (· ≥ ·) f :=
    Filter.isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩
  have hbound_map : (Filter.map path (𝓝[<] (1 : ℝ))).IsCoboundedUnder (· ≥ ·) f :=
    Filter.isCoboundedUnder_ge_of_le _ (x := ⊤) (fun _ => le_top)
  have hliminf_map := Filter.liminf_le_liminf_of_le hpath (hf := hbound_map) (hg := hbound)
  rw [← Filter.liminf_comp] at hliminf_map
  have hliminf : f y ≤
      Filter.liminf (fun t : ℝ => f ((1 - t) • x + t • y)) (𝓝[<] (1 : ℝ)) :=
    hliminf_y.trans hliminf_map
  cases hfy : f y using EReal.rec with
  | bot =>
      have hybot : f y ≠ (⊥ : EReal) := hfproper.2.2 y (by simp)
      exact (hybot hfy).elim
  | top =>
      have hlimsup :
          Filter.limsup (fun t : Real => f ((1 - t) • x + t • y))
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) ≤ (⊤ : EReal) :=
        le_top
      have hliminf' :
          (⊤ : EReal) ≤
            Filter.liminf (fun t : Real => f ((1 - t) • x + t • y))
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) := by
        simpa [hfy] using hliminf
      simpa [hfy] using
        (tendsto_of_le_liminf_of_limsup_le hliminf' hlimsup)
  | coe r =>
      obtain ⟨hfx_ne_bot, hfx_ne_top⟩ :=
        (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite Set.univ f).mp hfproper
          |>.2.2 (x : Fin n → ℝ) hx
      set α : Real := (f x).toReal
      have hα' : f x = (α : EReal) := by
        simpa [α] using (EReal.coe_toReal hfx_ne_top hfx_ne_bot).symm
      have hnotbot : ∀ z ∈ (Set.univ : Set (Fin n → Real)), f z ≠ ⊥ := by
        simpa using hfproper.2.2
      have hseg_ineq :
          ∀ t : Real, 0 < t → t < 1 →
            f ((1 - t) • x + t • y) ≤
              ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
        have hconv_seg :=
          (convexFunctionOn_iff_segment_inequality (C := Set.univ) (f := f)
            (hC := convex_univ) hnotbot).1 hfproper.1
        intro t ht0 ht1
        simpa using hconv_seg x (by simp) y (by simp) t ht0 ht1
      have hpos' : ∀ᶠ t in 𝓝 (1 : Real), 0 < t := by
        simpa using! (Ioi_mem_nhds (a := (0 : Real)) (b := (1 : Real)) (by linarith))
      have hpos : ∀ᶠ t in nhdsWithin (1 : Real) (Set.Iio (1 : Real)), 0 < t := by
        exact eventually_nhdsWithin_of_eventually_nhds hpos'
      have hlt : ∀ᶠ t in nhdsWithin (1 : Real) (Set.Iio (1 : Real)), t < (1 : Real) := by
        exact eventually_nhdsWithin_of_forall (s := Set.Iio (1 : Real)) (a := (1 : Real))
          (fun t ht => ht)
      have h_eventually :
          ∀ᶠ t in nhdsWithin (1 : Real) (Set.Iio (1 : Real)),
            f ((1 - t) • x + t • y) ≤
              ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y := by
        refine (hpos.and hlt).mono ?_
        intro t ht
        exact hseg_ineq t ht.1 ht.2
      have hlimsup_le :
          Filter.limsup (fun t : Real => f ((1 - t) • x + t • y))
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) ≤
            Filter.limsup (fun t : Real =>
                ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y)
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) :=
        Filter.limsup_le_limsup h_eventually
      have h_tendsto_real :
          Filter.Tendsto (fun t : ℝ => (1 - t) * α + t * r)
            (𝓝[<] (1 : ℝ)) (𝓝 r) := by
        have h := (AffineMap.lineMap_continuous (p := α) (q := r)).tendsto (1 : ℝ)
        change Filter.Tendsto (fun t : ℝ => AffineMap.lineMap α r t) (𝓝 (1 : ℝ)) (𝓝 _) at h
        rw [AffineMap.lineMap_apply_one] at h
        simpa only [AffineMap.lineMap_apply_ring] using h.mono_left
          (nhdsWithin_le_nhds : 𝓝[<] (1 : ℝ) ≤ 𝓝 1)
      have h_tendsto_ereal :
          Filter.Tendsto (fun t : Real =>
              (((1 - t) * α + t * r : Real) : EReal))
            (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) (𝓝 (r : EReal)) := by
        exact (EReal.tendsto_coe.2 h_tendsto_real)
      have hlimsup_eq :
          Filter.limsup (fun t : Real =>
                (((1 - t) * α + t * r : Real) : EReal))
            (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) = (r : EReal) :=
        Filter.Tendsto.limsup_eq h_tendsto_ereal
      have hlimsup' :
          Filter.limsup (fun t : Real => f ((1 - t) • x + t • y))
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) ≤ (r : EReal) := by
        calc
          Filter.limsup (fun t : Real => f ((1 - t) • x + t • y))
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) ≤
            Filter.limsup (fun t : Real =>
                ((1 - t : Real) : EReal) * f x + ((t : Real) : EReal) * f y)
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) := hlimsup_le
          _ = (r : EReal) := by
            simpa [hα', hfy, EReal.coe_add, EReal.coe_mul, hlimsup_eq]
      have hliminf' :
          (r : EReal) ≤
            Filter.liminf (fun t : Real => f ((1 - t) • x + t • y))
              (nhdsWithin (1 : Real) (Set.Iio (1 : Real))) := by
        simpa [hfy] using hliminf
      simpa [hfy] using
        (tendsto_of_le_liminf_of_limsup_le hliminf' hlimsup')
