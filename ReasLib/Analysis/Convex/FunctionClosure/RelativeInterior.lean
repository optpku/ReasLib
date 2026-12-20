/-
Project repository: https://github.com/optpku/ReasLib
-/

module

/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Xinyi Guo, Zaiwen Wen
-/

public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.EpigraphInterior
public import ReasLib.Analysis.AffineSpace.Basic
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Topology.Semicontinuity.Neighborhood

/-!
# Convex closure and relative interiors

The closure of a proper convex function is closed and proper and agrees
with the original function on the relative interior of its effective
domain. Convex functions with the same relative interior of their
effective domains and equal values there have equal closures.

Taking the closure can add only relative boundary points to the
effective domain. Its set closure, relative interior, and affine dimension
are preserved. A proper convex function with an affine effective domain
is already closed.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 7.
-/

public section

open scoped Topology

/-- Convex functions with the same relative interior of their effective domains
and the same values on that relative interior have equal convex closures. -/
theorem convexFunctionClosure_eq_of_agree_on_ri_effectiveDomain {n : Nat}
    {f g : (Fin n → Real) → EReal}
    (hf : ConvexFunction f) (hg : ConvexFunction g)
    (hri :
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f) =
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) g))
    (hagree :
      ∀ x ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f),
        f (x : Fin n → Real) = g (x : Fin n → Real)) :
    convexFunctionClosure f = convexFunctionClosure g := by
  classical
  have hri_epi :=
    riEpigraph_eq_of_agree_on_ri_effectiveDomain (n := n) (f := f) (g := g) hf hg hri hagree
  have hcl_embedded :=
    closure_embedded_epigraph_eq_of_riEpigraph_eq (n := n) (f := f) (g := g) hf hg hri_epi
  have hcl_epi :
      closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) =
        closure (epigraph (S := (Set.univ : Set (Fin n → Real))) g) :=
    closure_epigraph_eq_of_embedded_closure_eq (n := n) (f := f) (g := g) hcl_embedded
  by_cases hbot : ∃ x, f x = (⊥ : EReal)
  · have hbot_ri :=
      exists_bot_on_ri_effectiveDomain_of_exists_bot (n := n) (f := f) hf hbot
    rcases hbot_ri with ⟨y, hyri, hybot⟩
    have hbot_g : ∃ x, g x = (⊥ : EReal) := by
      refine ⟨y, ?_⟩
      have hfg : f y = g y := hagree y hyri
      simpa [hfg] using hybot
    have hcl_f :
        convexFunctionClosure f = (fun _ => (⊥ : EReal)) :=
      convexFunctionClosure_eq_bot_of_exists_bot (f := f) hbot
    have hcl_g :
        convexFunctionClosure g = (fun _ => (⊥ : EReal)) :=
      convexFunctionClosure_eq_bot_of_exists_bot (f := g) hbot_g
    simp [hcl_f, hcl_g]
  · have hbf : ∀ x, f x ≠ (⊥ : EReal) := by
      intro x hx
      exact hbot ⟨x, hx⟩
    have hbg : ∀ x, g x ≠ (⊥ : EReal) := by
      intro x hx
      have hbot_g : ∃ x, g x = (⊥ : EReal) := ⟨x, hx⟩
      rcases
          exists_bot_on_ri_effectiveDomain_of_exists_bot (n := n) (f := g) hg hbot_g with
        ⟨y, hyri, hybot⟩
      have hyri_f :
          y ∈
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
        simpa [hri.symm] using hyri
      have hfg : f y = g y := hagree y hyri_f
      exact hbot ⟨y, by simpa [hfg] using hybot⟩
    exact
      convexFunctionClosure_eq_of_epigraph_closure_eq (n := n) (f := f) (g := g)
        hbf hbg hcl_epi

set_option maxHeartbeats 400000 in
/-- A proper convex function agrees with its convex closure on the relative
interior of its effective domain. -/
lemma convexFunctionClosure_eq_on_ri {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    ∀ x ∈
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f),
      convexFunctionClosure f x = f x := by
  classical
  intro x hx
  have hconv : ConvexFunction f := by
    simpa [ConvexFunction] using hf.1
  let C := euclideanEpigraph f
  set y : EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x with hy
  let coords1 := EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)
  let first1 : EuclideanSpace Real (Fin 1) → Real := fun z => coords1 z 0
  let Cy : EuclideanSpace Real (Fin n) → Set (EuclideanSpace Real (Fin 1)) :=
    fun y => {z | appendAffineEquiv n 1 (y, z) ∈ C}
  let P : EuclideanSpace Real (Fin (n + 1)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
    (LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin n))
        (M₂ := EuclideanSpace Real (Fin 1))).comp
      (appendAffineEquiv n 1).symm.linear.toLinearMap
  let M : AffineSubspace Real (EuclideanSpace Real (Fin (n + 1))) :=
    AffineSubspace.mk' (appendAffineEquiv n 1 (y, 0)) (LinearMap.ker P)
  have hM_eq :
      (M : Set _) = {w | P w = y} ∧
        (M : Set _) ∩ C = (fun z => appendAffineEquiv n 1 (y, z)) '' (Cy y) := by
    simpa [C, y, Cy, P, M] using
      (section_fiber_affineSubspace_eq (m := n) (p := 1) (C := C) (y := y))
  have hconv_C : Convex ℝ C := by
    exact convex_embedded_epigraph hconv
  rcases
      exists_riEpigraph_point_on_vertical_line (n := n) (f := f) hf
        (x := x) hx with
    ⟨μ0, hri0⟩
  set z0 : EuclideanSpace Real (Fin 1) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => μ0) with hz0
  set p0 : EuclideanSpace Real (Fin (n + 1)) := appendAffineEquiv n 1 (y, z0) with hp0
  have hp0_ri : p0 ∈ euclideanRelativeInterior (n + 1) C := by
    simpa [riEpigraph, C, euclideanEpigraph, y, z0, p0] using hri0
  have hp0C : p0 ∈ C :=
    (euclideanRelativeInterior_subset_closure (n + 1) C).1 hp0_ri
  have hz0Cy : z0 ∈ Cy y := by
    simpa [Cy, p0] using hp0C
  have hp0MC : p0 ∈ (M : Set _) ∩ C := by
    have hMC : (M : Set _) ∩ C = (fun z => appendAffineEquiv n 1 (y, z)) '' (Cy y) :=
      hM_eq.2
    have : p0 ∈ (fun z => appendAffineEquiv n 1 (y, z)) '' (Cy y) :=
      ⟨z0, hz0Cy, rfl⟩
    simpa [hMC, p0] using this
  have hp0M : p0 ∈ (M : Set _) := hp0MC.1
  have hM_nonempty :
      ((M : Set _) ∩ euclideanRelativeInterior (n + 1) C).Nonempty :=
    ⟨p0, ⟨hp0M, hp0_ri⟩⟩
  have hcl_eq :
      closure ((M : Set _) ∩ C) = (M : Set _) ∩ closure C :=
    (euclideanRelativeInterior_inter_affineSubspace_eq_and_closure_eq
        (n := n + 1) (C := C) hconv_C M hM_nonempty).2
  have hx_pre :
      x ∈
        (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f :=
    (euclideanRelativeInterior_subset_closure n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f)).1 hx
  have hx_eff :
      (x : Fin n → Real) ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
    simpa using hx_pre
  have hx_lt_top : f (x : Fin n → Real) < (⊤ : EReal) := by
    have hx' :
        (x : Fin n → Real) ∈
          {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal)} := by
      simpa [effectiveDomain_eq] using hx_eff
    exact hx'.2
  have hx_ne_bot : f (x : Fin n → Real) ≠ (⊥ : EReal) :=
    hf.2.2 _ (by simp)
  have hx_real : ∃ r : Real, f (x : Fin n → Real) = (r : EReal) := by
    cases hfx : f (x : Fin n → Real) using EReal.rec with
    | bot =>
        exact (False.elim (hx_ne_bot (by simp [hfx])))
    | top =>
        exfalso
        simp [hfx] at hx_lt_top
    | coe r =>
        exact ⟨r, rfl⟩
  rcases hx_real with ⟨r, hfx⟩
  have hCy_mem :
      ∀ z, z ∈ Cy y ↔ f (x : Fin n → Real) ≤ (first1 z : EReal) := by
    simpa [C, y, Cy, first1] using!
      (embedded_epigraph_section_mem_iff (n := n) (f := f) (x : Fin n → Real))
  have hcont_first1 : Continuous first1 := by
    simpa [first1] using!
      (continuous_apply 0).comp
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).continuous
  let φ : EuclideanSpace Real (Fin (n + 1)) → Real :=
    fun w => first1 ((appendAffineEquiv n 1).linear.symm w).2
  have hcont_phi : Continuous φ := by
    have hcont_symm :
        Continuous (fun w : EuclideanSpace Real (Fin (n + 1)) =>
          (appendAffineEquiv n 1).linear.symm w) := by
      simpa using
        (appendAffineEquiv n 1).linear.symm.toContinuousLinearEquiv.continuous
    have hcont_snd :
        Continuous (fun w : EuclideanSpace Real (Fin (n + 1)) =>
          ((appendAffineEquiv n 1).linear.symm w).2) := by
      simpa using! (continuous_snd.comp hcont_symm)
    exact hcont_first1.comp hcont_snd
  have hMC_eq' :
      (M : Set _) ∩ C = {w | w ∈ (M : Set _) ∧ f (x : Fin n → Real) ≤ (φ w : EReal)} := by
    ext w; constructor
    · rintro ⟨hwM, hwC⟩
      have hwM' : w ∈ {w | P w = y} := by
        simpa [hM_eq.1] using hwM
      have hwP : P w = y := by
        simpa [Set.mem_ofPred_eq] using hwM'
      set z : EuclideanSpace Real (Fin 1) := ((appendAffineEquiv n 1).linear.symm w).2 with hz
      have hwP' : ((appendAffineEquiv n 1).linear.symm w).1 = y := by
        simpa [P] using hwP
      have hpair : (appendAffineEquiv n 1).linear.symm w = (y, z) := by
        ext <;> simp [hwP', hz]
      have hw_eq_linear : w = (appendAffineEquiv n 1).linear (y, z) := by
        have := congrArg (fun v => (appendAffineEquiv n 1).linear v) hpair
        simpa using this
      have hw_eq : w = appendAffineEquiv n 1 (y, z) := by
        have happ :
            (appendAffineEquiv n 1).linear (y, z) = appendAffineEquiv n 1 (y, z) := by
          have h :=
            congrArg (fun f => f (y, z)) (appendAffineEquiv_eq_linear_toAffineEquiv n 1)
          simpa using h.symm
        calc
          w = (appendAffineEquiv n 1).linear (y, z) := hw_eq_linear
          _ = appendAffineEquiv n 1 (y, z) := happ
      have hzCy : z ∈ Cy y := by
        simpa [Cy, hw_eq] using hwC
      have hle : f (x : Fin n → Real) ≤ (first1 z : EReal) := (hCy_mem z).1 hzCy
      have hphi : φ w = first1 z := by
        simp [φ, hz]
      exact ⟨hwM, by simpa [hphi] using hle⟩
    · rintro ⟨hwM, hle⟩
      have hwM' : w ∈ {w | P w = y} := by
        simpa [hM_eq.1] using hwM
      have hwP : P w = y := by
        simpa [Set.mem_ofPred_eq] using hwM'
      set z : EuclideanSpace Real (Fin 1) := ((appendAffineEquiv n 1).linear.symm w).2 with hz
      have hwP' : ((appendAffineEquiv n 1).linear.symm w).1 = y := by
        simpa [P] using hwP
      have hpair : (appendAffineEquiv n 1).linear.symm w = (y, z) := by
        ext <;> simp [hwP', hz]
      have hw_eq_linear : w = (appendAffineEquiv n 1).linear (y, z) := by
        have := congrArg (fun v => (appendAffineEquiv n 1).linear v) hpair
        simpa using this
      have hw_eq : w = appendAffineEquiv n 1 (y, z) := by
        have happ :
            (appendAffineEquiv n 1).linear (y, z) = appendAffineEquiv n 1 (y, z) := by
          have h :=
            congrArg (fun f => f (y, z)) (appendAffineEquiv_eq_linear_toAffineEquiv n 1)
          simpa using h.symm
        calc
          w = (appendAffineEquiv n 1).linear (y, z) := hw_eq_linear
          _ = appendAffineEquiv n 1 (y, z) := happ
      have hphi : φ w = first1 z := by
        simp [φ, hz]
      have hzCy : z ∈ Cy y := (hCy_mem z).2 (by simpa [hphi] using hle)
      have hwC : w ∈ C := by
        simpa [Cy, hw_eq] using hzCy
      exact ⟨hwM, hwC⟩
  have hMC_closed : IsClosed ((M : Set _) ∩ C) := by
    have hM_closed :
        IsClosed (M : Set (EuclideanSpace Real (Fin (n + 1)))) := by
      simpa using (affineSubspace_isClosed (n + 1) M)
    have hpre : IsClosed {w | f (x : Fin n → Real) ≤ (φ w : EReal)} := by
      have hpre' : IsClosed (φ ⁻¹' Set.Ici r) :=
        (isClosed_Ici.preimage hcont_phi)
      have hpre'' : {w | f (x : Fin n → Real) ≤ (φ w : EReal)} = φ ⁻¹' Set.Ici r := by
        ext w
        simp [hfx, EReal.coe_le_coe_iff, Set.mem_ofPred_eq]
      simpa [hpre''] using hpre'
    have hpre'' :
        {w | w ∈ (M : Set _) ∧ f (x : Fin n → Real) ≤ (φ w : EReal)} =
          (M : Set _) ∩ {w | f (x : Fin n → Real) ≤ (φ w : EReal)} := by
        ext w; constructor <;> intro hw <;> exact hw
    have hclosed' :
        IsClosed {w | w ∈ (M : Set _) ∧ f (x : Fin n → Real) ≤ (φ w : EReal)} := by
      simpa [hpre''] using! hM_closed.inter hpre
    simpa [hMC_eq'] using hclosed'
  have hMC_eq :
      (M : Set _) ∩ closure C = (M : Set _) ∩ C := by
    have hcl' : closure ((M : Set _) ∩ C) = (M : Set _) ∩ C := hMC_closed.closure_eq
    calc
      (M : Set _) ∩ closure C = closure ((M : Set _) ∩ C) := by
        symm
        exact hcl_eq
      _ = (M : Set _) ∩ C := hcl'
  have hle_iff :
      ∀ μ : Real,
        convexFunctionClosure f (x : Fin n → Real) ≤ (μ : EReal) ↔
          f (x : Fin n → Real) ≤ (μ : EReal) := by
    intro μ
    set z : EuclideanSpace Real (Fin 1) :=
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin 1)).symm (fun _ : Fin 1 => μ) with hz
    set p : EuclideanSpace Real (Fin (n + 1)) := appendAffineEquiv n 1 (y, z) with hp
    have hpM : p ∈ (M : Set _) := by
      have hproj :
          let e := appendAffineEquiv n 1
          let P' : EuclideanSpace Real (Fin (n + 1)) →ₗ[Real] EuclideanSpace Real (Fin n) :=
            (LinearMap.fst (R := Real) (M := EuclideanSpace Real (Fin n))
                (M₂ := EuclideanSpace Real (Fin 1))).comp e.symm.linear.toLinearMap
          let Cy' : EuclideanSpace Real (Fin n) → Set (EuclideanSpace Real (Fin 1)) :=
            fun y => {z | e (y, z) ∈ C}
          let D : Set (EuclideanSpace Real (Fin n)) := {y | (Cy' y).Nonempty}
          P' (e (y, z)) = y := by
        simpa [C] using
          (section_D_eq_image_projection (m := n) (p := 1) (C := C) (y := y) (z := z)).2
      have hproj' : P p = y := by
        simpa [p, P] using hproj
      have hpM' : p ∈ {w | P w = y} := by
        simpa [Set.mem_ofPred_eq] using hproj'
      simpa [hM_eq.1] using hpM'
    have hp_closure :
        p ∈ closure C ↔ p ∈ C := by
      have hpM' : p ∈ (M : Set _) := hpM
      have hpM_cl :
          p ∈ (M : Set _) ∩ closure C ↔ p ∈ (M : Set _) ∩ C := by
        simpa [hpM'] using congrArg (fun s => p ∈ s) hMC_eq
      constructor
      · intro hpC
        have : p ∈ (M : Set _) ∩ closure C := ⟨hpM, hpC⟩
        have : p ∈ (M : Set _) ∩ C := (hpM_cl).1 this
        exact this.2
      · intro hpC
        have : p ∈ (M : Set _) ∩ C := ⟨hpM, hpC⟩
        have : p ∈ (M : Set _) ∩ closure C := (hpM_cl).2 this
        exact this.2
    have h_epi :=
      (epigraph_convexFunctionClosure_eq_closure_epigraph f
        (fun u => hf.2.2 u (Set.mem_univ u))).1
    have hclosed :
        p ∈ closure C ↔
          ((x : Fin n → Real), μ) ∈ closure (epigraph Set.univ f) :=
      mem_closure_euclideanEpigraph_iff (f := f) (x : Fin n → Real) μ
    have hsection : p ∈ C ↔ f (x : Fin n → Real) ≤ (μ : EReal) :=
      mem_euclidean_epigraph_iff (f := f) (x : Fin n → Real) μ
    calc
      convexFunctionClosure f (x : Fin n → Real) ≤ (μ : EReal) ↔
          ((x : Fin n → Real), μ) ∈ epigraph Set.univ (convexFunctionClosure f) :=
        mem_epigraph_univ_iff.symm
      _ ↔ ((x : Fin n → Real), μ) ∈ closure (epigraph Set.univ f) := by rw [h_epi]
      _ ↔ p ∈ closure C := hclosed.symm
      _ ↔ p ∈ C := hp_closure
      _ ↔ f (x : Fin n → Real) ≤ (μ : EReal) := hsection
  apply le_antisymm (convexFunctionClosure_le_self f (x : Fin n → Real))
  by_contra! hlt
  obtain ⟨μ, hcl, hfμ⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
  exact hfμ.not_ge ((hle_iff μ).mp hcl.le)

/-- The convex closure of a proper convex extended-real-valued function on a finite-dimensional
real coordinate space is closed and proper convex and agrees with the function on the relative
interior of its effective domain. -/
theorem convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri
    {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    (ERealFunction.ClosedConvexFunction (convexFunctionClosure f) ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → Real))
          (convexFunctionClosure f)) ∧
      ∀ x ∈
        euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f),
        convexFunctionClosure f x = f x := by
  have hbot : ∀ x, f x ≠ (⊥ : EReal) :=
    fun x => hf.2.2 x (Set.mem_univ x)
  have hconv : ConvexFunction f := hf.1
  have h_epi := (epigraph_convexFunctionClosure_eq_closure_epigraph f hbot).1
  have hconv_closure : ConvexFunction (convexFunctionClosure f) := by
    change Convex ℝ (epigraph Set.univ (convexFunctionClosure f))
    rw [h_epi]
    have hconv_epi : Convex ℝ (epigraph Set.univ f) := hf.1
    exact hconv_epi.closure
  have hclosed_epi : IsClosed (epigraph Set.univ (convexFunctionClosure f)) :=
    h_epi.symm ▸ isClosed_closure
  have hlsc : LowerSemicontinuous (convexFunctionClosure f) :=
    (lowerSemicontinuous_iff_closed_sublevel_iff_closed_epigraph (convexFunctionClosure f)).1.mpr
      (closed_sublevel_of_closed_epigraph hclosed_epi)
  have hagree := convexFunctionClosure_eq_on_ri hf
  have hne_epi : (epigraph Set.univ (convexFunctionClosure f)).Nonempty := by
    rw [h_epi]
    exact closure_nonempty_iff.mpr hf.2.1
  have hfinite : ∃ x, convexFunctionClosure f x ≠ (⊤ : EReal) ∧
      convexFunctionClosure f x ≠ (⊥ : EReal) := by
    rcases hf.2.1 with ⟨⟨x0, μ0⟩, hx0⟩
    have hle0 : f x0 ≤ (μ0 : EReal) := mem_epigraph_univ_iff.mp hx0
    have hμ0_lt : (μ0 : EReal) < (↑(μ0 + 1) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right μ0 zero_lt_one)
    obtain ⟨x1, hx1_ri, hlt1⟩ :=
      exists_lt_on_ri_effectiveDomain_of_convexFunction hconv
        ⟨x0, lt_of_le_of_lt hle0 hμ0_lt⟩
    refine ⟨(x1 : Fin n → Real), ?_⟩
    rw [hagree x1 hx1_ri]
    exact ⟨(lt_trans hlt1 (EReal.coe_lt_top (μ0 + 1))).ne, hbot x1⟩
  have hproper : ProperConvexFunctionOn Set.univ (convexFunctionClosure f) := by
    refine ⟨hconv_closure, hne_epi, ?_⟩
    intro x hx hxbot
    have himproper : ImproperConvexFunctionOn Set.univ (convexFunctionClosure f) :=
      ⟨hconv_closure, fun hproper' => hproper'.2.2 x hx hxbot⟩
    obtain ⟨x1, hnottop, hnotbot⟩ := hfinite
    rcases lowerSemicontinuous_improperConvexFunction_no_finite_values himproper hlsc x1 with
      htop' | hbot'
    · exact hnottop htop'
    · exact hnotbot hbot'
  exact ⟨⟨⟨hconv_closure, hlsc⟩, hproper⟩, hagree⟩

/-- The effective domain of `f` is contained in the effective domain of its closure. -/
lemma domf_subset_domcl_of_closure_le {n : Nat} (f : (Fin n → Real) → EReal) :
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) f ⊆
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f) := by
  intro x hx
  have hx' :
      (x : Fin n → Real) ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
    simpa using hx
  have hx_lt : f x < (⊤ : EReal) := by
    have hx'' :
        (x : Fin n → Real) ∈
          {x | x ∈ (Set.univ : Set (Fin n → Real)) ∧ f x < (⊤ : EReal)} := by
      simpa [effectiveDomain_eq] using hx'
    exact hx''.2
  have hle : convexFunctionClosure f x ≤ f x :=
    (convexFunctionClosure_le_self (f := f)) x
  have hxcl_lt : convexFunctionClosure f x < (⊤ : EReal) := lt_of_le_of_lt hle hx_lt
  have hxcl :
      (x : Fin n → Real) ∈
        {x |
          x ∈ (Set.univ : Set (Fin n → Real)) ∧
            convexFunctionClosure f x < (⊤ : EReal)} := by
    exact ⟨by simp, hxcl_lt⟩
  have hxcl' :
      (x : Fin n → Real) ∈
        effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f) := by
    simpa [effectiveDomain_eq] using hxcl
  simpa using hxcl'

/-- The effective domain of the closure lies in the closure of the effective domain. -/
lemma domcl_subset_closure_domf {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f) ⊆
      closure
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
  classical
  intro x hx
  have hx' :
      (x : Fin n → Real) ∈
        effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f) := by
    simpa using hx
  have hx'' :
      (x : Fin n → Real) ∈
        (LinearMap.fst ℝ (Fin n → Real) Real) ''
          epigraph (S := (Set.univ : Set (Fin n → Real))) (convexFunctionClosure f) := by
    simpa [effectiveDomain_eq_image_fst] using hx'
  have hbot : ∀ x, f x ≠ (⊥ : EReal) := by
    intro x
    exact hf.2.2 x (by simp)
  have hepi :
      epigraph (S := (Set.univ : Set (Fin n → Real))) (convexFunctionClosure f) =
        closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) :=
    (epigraph_convexFunctionClosure_eq_closure_epigraph (f := f) hbot).1
  have hx''' :
      (x : Fin n → Real) ∈
        (LinearMap.fst ℝ (Fin n → Real) Real) ''
          closure (epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
    simpa [hepi] using hx''
  have hcont :
      Continuous (LinearMap.fst ℝ (Fin n → Real) Real) :=
    (LinearMap.fst ℝ (Fin n → Real) Real).continuous_of_finiteDimensional
  have hsubset :=
    image_closure_subset_closure_image
      (f := LinearMap.fst ℝ (Fin n → Real) Real)
      (s := epigraph (S := (Set.univ : Set (Fin n → Real))) f) hcont
  have hxcl :
      (x : Fin n → Real) ∈
        closure
          ((LinearMap.fst ℝ (Fin n → Real) Real) ''
            epigraph (S := (Set.univ : Set (Fin n → Real))) f) := by
    exact hsubset hx'''
  have hxcl' :
      (x : Fin n → Real) ∈
        closure (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
    simpa [effectiveDomain_eq_image_fst] using hxcl
  have hxpre :
      x ∈ (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        closure (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
    simpa using hxcl'
  have hopen :
      IsOpenMap (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) := by
    simpa using! (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).isOpenMap
  have hcont' :
      Continuous (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) := by
    simpa using! (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).continuous
  have hxcl'' :
      x ∈
        closure
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
    simpa [hopen.preimage_closure_eq_closure_preimage hcont'
      (s := effectiveDomain (Set.univ : Set (Fin n → Real)) f)] using hxpre
  exact hxcl''

/-- If `domcl` lies in `closure domf`, then it lies in `domf` or its relative boundary. -/
private lemma domcl_subset_domf_union_rbd {n : Nat}
    {domf domcl : Set (EuclideanSpace Real (Fin n))} (hsubset : domcl ⊆ closure domf) :
    domcl ⊆ domf ∪ euclideanRelativeBoundary n domf := by
  intro x hx
  have hxcl : x ∈ closure domf := hsubset hx
  by_cases hxdom : x ∈ domf
  · exact Or.inl hxdom
  · have hri_sub : euclideanRelativeInterior n domf ⊆ domf :=
      (euclideanRelativeInterior_subset_closure n domf).1
    have hxnotri : x ∉ euclideanRelativeInterior n domf := by
      intro hxri
      exact hxdom (hri_sub hxri)
    have hxrbd : x ∈ euclideanRelativeBoundary n domf := by
      exact ⟨hxcl, hxnotri⟩
    exact Or.inr hxrbd

/-- If `f` is a proper convex function, then `dom (cl f)` differs from
`dom f` at most by including some additional relative boundary points of `dom f`.
In particular, `dom (cl f)` and `dom f` have the same closure and relative interior, as well
as the same dimension. -/
theorem convexFunctionClosure_domain_spec
    {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f) :
    let domf : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) f
    let domcl : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f)
    domf ⊆ domcl ∧
      domcl ⊆ domf ∪ euclideanRelativeBoundary n domf ∧
      closure domcl = closure domf ∧
      euclideanRelativeInterior n domcl = euclideanRelativeInterior n domf ∧
      Module.finrank Real (affineSpan Real domcl).direction =
        Module.finrank Real (affineSpan Real domf).direction := by
  classical
  set domf : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) f with hdomf
  set domcl : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f) with hdomcl
  have hdomf_sub : domf ⊆ domcl := by
    simpa [hdomf, hdomcl] using (domf_subset_domcl_of_closure_le (f := f))
  have hdomcl_sub : domcl ⊆ closure domf := by
    simpa [hdomf, hdomcl] using (domcl_subset_closure_domf (f := f) hf)
  have hdomcl_union : domcl ⊆ domf ∪ euclideanRelativeBoundary n domf :=
    domcl_subset_domf_union_rbd (domf := domf) (domcl := domcl) hdomcl_sub
  have hclosure : closure domcl = closure domf :=
    subset_antisymm (closure_minimal hdomcl_sub isClosed_closure) (closure_mono hdomf_sub)
  have hconv_domf : Convex Real domf := by
    have hconv_eff :
        Convex Real (effectiveDomain (Set.univ : Set (Fin n → Real)) f) :=
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f) hf.1
    simpa [hdomf] using!
      (Convex.linear_preimage
        (s := effectiveDomain (Set.univ : Set (Fin n → Real)) f) hconv_eff
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap)
  have hproper_cl :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f) :=
    (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := f) hf).1.2
  have hconv_domcl : Convex Real domcl := by
    have hconv_eff :
        Convex Real
          (effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f)) :=
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real)))
        (f := convexFunctionClosure f) hproper_cl.1
    simpa [hdomcl] using!
      (Convex.linear_preimage
        (s := effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f))
        hconv_eff (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).toLinearMap)
  have hri :
      euclideanRelativeInterior n domcl = euclideanRelativeInterior n domf :=
    euclideanRelativeInterior_eq_of_closure_eq n domcl domf hconv_domcl hconv_domf hclosure
  have hspan : affineSpan Real domcl = affineSpan Real domf := by
    calc
      affineSpan Real domcl = affineSpan Real (closure domcl) := by
        symm
        simp [affineSpan_closure_eq n domcl]
      _ = affineSpan Real (closure domf) := by simp [hclosure]
      _ = affineSpan Real domf := by
        simp [affineSpan_closure_eq n domf]
  refine ⟨hdomf_sub, hdomcl_union, hclosure, hri, ?_⟩
  simpa using congrArg (fun s => Module.finrank Real s.direction) hspan

/-- Affine sets have full relative interior and empty relative boundary. -/
private lemma ri_eq_and_boundary_empty_of_isAffineSet {n : Nat}
    {C : Set (EuclideanSpace Real (Fin n))}
    (hC :
      IsAffineSet n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' C)) :
    euclideanRelativeInterior n C = C ∧ euclideanRelativeBoundary n C = ∅ := by
  classical
  let e : (Fin n → Real) →ᵃ[Real] EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm.toLinearMap.toAffineMap
  rcases
      (isAffineSet_iff_affineSubspace n
            ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' C)).1 hC with
    ⟨s, hs⟩
  let s' : AffineSubspace Real (EuclideanSpace Real (Fin n)) := s.map e
  have hs' : (s' : Set (EuclideanSpace Real (Fin n))) = C := by
    ext x; constructor
    · intro hx
      rcases hx with ⟨y, hy, rfl⟩
      have hy' :
          y ∈ (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' C := by
        simpa [hs] using hy
      rcases hy' with ⟨z, hz, rfl⟩
      simpa [e] using hz
    · intro hx
      have hx' :
          (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) x ∈
            (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' C := by
        exact ⟨x, hx, rfl⟩
      have hx'' :
          (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) x ∈ s := by
        simpa [hs.symm] using hx'
      refine ⟨(fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) x, hx'', ?_⟩
      simp [e]
  have hrel :
      euclideanRelativelyOpen n (s' : Set (EuclideanSpace Real (Fin n))) ∧
        IsClosed (s' : Set (EuclideanSpace Real (Fin n))) :=
    affineSubspace_relativelyOpen_closed n s'
  have hri : euclideanRelativeInterior n C = C := by
    simpa [hs'] using! hrel.1
  have hcl : closure C = C := by
    simpa [hs'] using hrel.2.closure_eq
  have hrbd : euclideanRelativeBoundary n C = ∅ := by
    simp [euclideanRelativeBoundary, hri, hcl]
  exact ⟨hri, hrbd⟩

/-- The convex closure of a proper convex function with affine effective domain has the same
effective domain. -/
lemma domcl_eq_domf_of_affine_effectiveDomain {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (haff : IsAffineSet n (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    let domf : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) f
    let domcl : Set (EuclideanSpace Real (Fin n)) :=
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f)
    domcl = domf := by
  classical
  set domf : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) f with hdomf
  set domcl : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f) with hdomcl
  rcases
      (by
          simpa [hdomf.symm, hdomcl.symm] using
            (convexFunctionClosure_domain_spec
              (f := f) hf)) with
    ⟨hdomf_sub, hdomcl_sub, -, -, -⟩
  have himage_domf :
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' domf =
        effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
    ext x; constructor
    · intro hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa [hdomf] using hy
    · intro hx
      refine ⟨(EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x, ?_, ?_⟩
      · simpa [hdomf] using
          (show (fun y : EuclideanSpace Real (Fin n) => (y : Fin n → Real))
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) ∈
              effectiveDomain (Set.univ : Set (Fin n → Real)) f from
            by simpa using hx)
      · simp
  have haff_domf :
      IsAffineSet n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' domf) := by
    simpa [himage_domf] using haff
  have hrbd : euclideanRelativeBoundary n domf = ∅ :=
    (ri_eq_and_boundary_empty_of_isAffineSet (n := n) (C := domf) haff_domf).2
  have hdomcl_sub' : domcl ⊆ domf := by
    simpa [hrbd] using hdomcl_sub
  exact subset_antisymm hdomcl_sub' hdomf_sub

/-- A proper convex function with affine effective domain agrees everywhere with its convex closure. -/
lemma convexFunctionClosure_eq_of_affine_effectiveDomain {n : Nat} {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (haff : IsAffineSet n (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    convexFunctionClosure f = f := by
  classical
  set domf : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) f with hdomf
  set domcl : Set (EuclideanSpace Real (Fin n)) :=
    (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
      effectiveDomain (Set.univ : Set (Fin n → Real)) (convexFunctionClosure f) with hdomcl
  have hdomcl_eq : domcl = domf := by
    simpa [hdomf, hdomcl] using
      (domcl_eq_domf_of_affine_effectiveDomain (f := f) hf haff)
  have himage_domf :
      (fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' domf =
        effectiveDomain (Set.univ : Set (Fin n → Real)) f := by
    ext x; constructor
    · intro hx
      rcases hx with ⟨y, hy, rfl⟩
      simpa [hdomf] using hy
    · intro hx
      refine ⟨(EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x, ?_, ?_⟩
      · simpa [hdomf] using
          (show (fun y : EuclideanSpace Real (Fin n) => (y : Fin n → Real))
              ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x) ∈
              effectiveDomain (Set.univ : Set (Fin n → Real)) f from
            by simpa using hx)
      · simp
  have haff_domf :
      IsAffineSet n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) '' domf) := by
    simpa [himage_domf] using haff
  have hri : euclideanRelativeInterior n domf = domf :=
    (ri_eq_and_boundary_empty_of_isAffineSet (n := n) (C := domf) haff_domf).1
  funext x
  let x' : EuclideanSpace Real (Fin n) :=
    (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)).symm x
  have hx'coe : (x' : Fin n → Real) = x := by
    simp [x']
  by_cases hx' : x' ∈ domf
  · have hxri : x' ∈ euclideanRelativeInterior n domf := by
      simpa [hri] using hx'
    have hxri' :
        x' ∈ euclideanRelativeInterior n
          ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
      simpa [hdomf] using hxri
    have hEq := (convexFunctionClosure_eq_on_ri (f := f) hf) x' hxri'
    simpa [hx'coe] using hEq
  · have hxcl : x' ∉ domcl := by
      simpa only [hdomcl_eq] using hx'
    have hfx_top : f x = ⊤ :=
      not_mem_effectiveDomain_univ_imp_eq_top (f := f) (by simpa [hdomf, hx'coe] using hx')
    have hcl_top : convexFunctionClosure f x = ⊤ :=
      not_mem_effectiveDomain_univ_imp_eq_top (f := convexFunctionClosure f)
        (by simpa [hdomcl, hx'coe] using hxcl)
    exact hcl_top.trans hfx_top.symm

/-- If `f` is a proper convex function such that `dom f` is an affine set
(which holds in particular if `f` is finite throughout `ℝ^n`), then `f` is closed. -/
theorem properConvexFunction_closed_of_affine_effectiveDomain {n : Nat}
    {f : (Fin n → Real) → EReal}
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f)
    (haff : IsAffineSet n (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ERealFunction.ClosedConvexFunction f := by
  have hclosed_cl : ERealFunction.ClosedConvexFunction (convexFunctionClosure f) :=
    (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri (f := f) hf).1.1
  have hcl_eq : convexFunctionClosure f = f :=
    convexFunctionClosure_eq_of_affine_effectiveDomain (f := f) hf haff
  simpa [hcl_eq] using hclosed_cl

/-- An everywhere-finite convex function on a finite real coordinate space is closed
and proper. -/
theorem ERealFunction.closedProper_of_convex_finite {n : ℕ} {f : (Fin n → ℝ) → EReal}
    (hf : ConvexFunction f) (hfinite : ∀ x, f x ≠ ⊤ ∧ f x ≠ ⊥) :
    ERealFunction.ClosedConvexFunction f ∧ ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
  have hdom : _root_.effectiveDomain Set.univ f = Set.univ := by
    ext x
    simp [_root_.effectiveDomain_eq, lt_top_iff_ne_top, (hfinite x).1]
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
    apply (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite Set.univ f).2
    refine ⟨hf, ?_, fun x _ => ⟨(hfinite x).2, (hfinite x).1⟩⟩
    rw [hdom]
    exact Set.univ_nonempty
  have haff : IsAffineSet n (_root_.effectiveDomain Set.univ f) := by
    rw [hdom]
    intro x y _ _ r
    exact Set.mem_univ _
  exact ⟨properConvexFunction_closed_of_affine_effectiveDomain hproper haff, hproper⟩

/-- A convex extended-real-valued function is lower semicontinuous at every point of the
relative interior of its effective domain, with respect to the ambient topology. -/
theorem convexFunction_lowerSemicontinuousAt_on_ri_effectiveDomain {n : Nat}
    {f : (Fin n → Real) → EReal} (hf : ConvexFunction f) :
    ∀ x ∈
      euclideanRelativeInterior n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f),
      LowerSemicontinuousAt f x := by
  classical
  intro x hxri
  by_cases hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f
  · have hclosed :
        ERealFunction.ClosedConvexFunction (convexFunctionClosure f) :=
      (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri
          (f := f) hproper).1.1
    have hagree :
        convexFunctionClosure f x = f x :=
      (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri
          (f := f) hproper).2 x hxri
    have hle : convexFunctionClosure f ≤ f := convexFunctionClosure_le_self (f := f)
    have hlscl : LowerSemicontinuousAt (convexFunctionClosure f) x := (hclosed.2 x)
    exact lowerSemicontinuousAt_of_le_of_eq hlscl hle hagree
  · have hconv : ConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := by
      simpa [ConvexFunction] using hf
    have himproper :
        ImproperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f := ⟨hconv, hproper⟩
    have hbot :
        f x = (⊥ : EReal) :=
      improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain (f := f) himproper x hxri
    have hlscl :
        LowerSemicontinuousAt (fun _ : (Fin n → Real) => (⊥ : EReal)) x :=
      lowerSemicontinuousAt_const
    have hle : (fun _ : (Fin n → Real) => (⊥ : EReal)) ≤ f := by
      intro x
      exact bot_le
    exact
      lowerSemicontinuousAt_of_le_of_eq hlscl hle (by simpa using hbot.symm)

/-- A convex extended-real-valued function is lower semicontinuous at every point outside
the relative boundary of its effective domain, with respect to the ambient topology. -/
theorem convexFunction_lowerSemicontinuousAt_off_relativeBoundary {n : Nat}
    {f : (Fin n → Real) → EReal} (hf : ConvexFunction f) :
    ∀ x ∉
      euclideanRelativeBoundary n
        ((fun x : EuclideanSpace Real (Fin n) => (x : Fin n → Real)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → Real)) f),
      LowerSemicontinuousAt f x := by
  intro x hx
  let e := EuclideanSpace.equiv (𝕜 := Real) (ι := Fin n)
  let dom := effectiveDomain (Set.univ : Set (Fin n → Real)) f
  change x ∉ closure (e ⁻¹' dom) \ euclideanRelativeInterior n (e ⁻¹' dom) at hx
  by_cases hxcl : x ∈ closure (e ⁻¹' dom)
  · have hxri : x ∈ euclideanRelativeInterior n (e ⁻¹' dom) := by
      by_contra h
      exact hx ⟨hxcl, h⟩
    exact convexFunction_lowerSemicontinuousAt_on_ri_effectiveDomain hf x hxri
  · have hxout : e x ∈ (closure dom)ᶜ := by
      rw [← e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous dom] at hxcl
      exact hxcl
    have hnhds : (closure dom)ᶜ ∈ 𝓝 (e x) := isClosed_closure.isOpen_compl.mem_nhds hxout
    change LowerSemicontinuousAt f (e x)
    rw [lowerSemicontinuousAt_iff]
    intro a ha
    filter_upwards [hnhds] with y hy
    have hy_top : f y = ⊤ :=
      not_mem_effectiveDomain_univ_imp_eq_top (f := f) (fun hy' => hy (subset_closure hy'))
    rw [hy_top]
    exact lt_of_lt_of_le ha le_top
