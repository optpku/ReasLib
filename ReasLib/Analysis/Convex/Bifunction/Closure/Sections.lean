/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.Sections
public import ReasLib.Analysis.Convex.Bifunction.Closure
public import ReasLib.Analysis.Convex.Bifunction.Domain
public import ReasLib.Analysis.Convex.Bifunction.PerturbationMultiplier
public import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Analysis.Convex.AffinePrecomp
import ReasLib.Analysis.Convex.FunctionClosure.LinearPreimage
import ReasLib.Analysis.Convex.ImproperFunction

/-!
# Sections of the convex bifunction closure

At a parameter in the relative interior of the primal domain, taking the
closure of the joint graph and then fixing the parameter gives the convex
closure of the corresponding section. The marginal infimum is unchanged at
such parameters. If the bifunction is proper, its graph closure has primal
domain between the original primal domain and the closure of that domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 29.
-/

@[expose] public section

namespace Bifunction

variable {m n : ℕ}

private def parameterProjection : (Fin (m + n) → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun z i := z (Fin.castAdd n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem prefix_image_domain (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal) :
    parameterProjection '' effectiveDomain Set.univ (bifunctionGraphFunction F) = primalDom F := by
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun j => z (Fin.natAdd m j), mem_effectiveDomain_imp_ne_top (f := bifunctionGraphFunction F) hz⟩
  · rintro ⟨x, hx⟩
    refine ⟨Fin.append u x, ?_, by ext i; simp [parameterProjection]⟩
    simpa [effectiveDomain_eq, bifunctionGraphFunction, lt_top_iff_ne_top] using hx

/-- Joint Jensen convexity makes the packed graph proper exactly when all section
values avoid bottom and some section value avoids top. -/
theorem properGraph_iff {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    (hF : ConvexBifunction F) :
    ProperConvexFunctionOn Set.univ (bifunctionGraphFunction F) ↔
      (∀ u x, F u x ≠ ⊥) ∧ (∃ u x, F u x ≠ ⊤) := by
  constructor
  · intro h
    refine ⟨fun u x => ?_, ?_⟩
    · simpa [bifunctionGraphFunction] using h.2.2 (Fin.append u x) (Set.mem_univ _)
    · obtain ⟨z, hz⟩ := properConvexFunctionOn_effectiveDomain_nonempty h
      exact ⟨fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd m j), mem_effectiveDomain_imp_ne_top (f := bifunctionGraphFunction F) hz⟩
  · rintro ⟨hbot, u, x, hx⟩
    apply (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite _ _).2
    refine ⟨hF, ⟨Fin.append u x, ?_⟩, fun z hz => ?_⟩
    · simpa [effectiveDomain_eq, bifunctionGraphFunction, lt_top_iff_ne_top] using hx
    · exact ⟨hbot _ _, mem_effectiveDomain_imp_ne_top (f := bifunctionGraphFunction F) hz⟩

/-- A relative-interior point of the primal domain lifts to a relative-interior
point of the packed graph domain if the packed graph has a convex epigraph. -/
theorem exists_graph_ri_of_mem_primal_ri
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : ConvexFunction (bifunctionGraphFunction F)) {u : Fin m → ℝ}
    (hu : u ∈ euclideanRelativeInterior_fin m (primalDom F)) :
    ∃ x : Fin n → ℝ, Fin.append u x ∈
      euclideanRelativeInterior_fin (m + n)
        (effectiveDomain Set.univ (bifunctionGraphFunction F)) := by
  let e := EuclideanSpace.equiv (Fin (m + n)) ℝ
  let e' := EuclideanSpace.equiv (Fin m) ℝ
  let D := effectiveDomain Set.univ (bifunctionGraphFunction F)
  let A := e'.symm.toLinearEquiv.toLinearMap.comp (parameterProjection.comp e.toLinearEquiv.toLinearMap)
  have hD : Convex ℝ D := effectiveDomain_convex hF
  have hC : Convex ℝ (e.symm '' D) :=
    hD.linear_image e.symm.toLinearEquiv.toLinearMap
  have hImage : A '' (e.symm '' D) = e'.symm '' primalDom F := by
    rw [← prefix_image_domain F]
    ext v
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨parameterProjection z, ⟨z, hz, rfl⟩, by simp [A]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨e.symm z, ⟨z, hz, rfl⟩, by simp [A]⟩
  have hp := (mem_euclideanRelativeInterior_fin_iff (n := m)).1 hu
  change e'.symm u ∈ euclideanRelativeInterior m (e'.symm '' primalDom F) at hp
  rw [← hImage,
    (euclideanRelativeInterior_image_linearMap_eq_and_image_closure_subset _ _ _ hC A).1] at hp
  obtain ⟨z, hz, hAz⟩ := hp
  have hprefix : parameterProjection (e z) = u := e'.symm.injective hAz
  refine ⟨fun j => e z (Fin.natAdd m j), ?_⟩
  rw [← hprefix]
  change Fin.append (fun i => e z (Fin.castAdd n i)) _ ∈ _
  rw [Fin.append_castAdd_natAdd]
  apply (mem_euclideanRelativeInterior_fin_iff (n := m + n)).2
  simpa [e] using hz

/-- For a proper packed graph, the primal domain of the graph closure lies in the
topological closure of the original primal domain. -/
theorem graphClosure_domain_subset_closure
    (F : (Fin m → ℝ) → (Fin n → ℝ) → EReal)
    (hF : ProperConvexFunctionOn Set.univ (bifunctionGraphFunction F)) :
    primalDom (convexBifunctionClosure F) ⊆ closure (primalDom F) := by
  let g : (Fin (m + n) → ℝ) → EReal :=
    bifunctionGraphFunction F
  let domg : Set (Fin (m + n) → ℝ) := effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) g
  let domcl : Set (Fin (m + n) → ℝ) :=
    effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) (convexFunctionClosure g)
  let A : (Fin (m + n) → ℝ) → (Fin m → ℝ) := fun z i => z (Fin.castAdd n i)
  have hclosure :
      ∀ z : Fin (m + n) → ℝ, z ∈ domcl → z ∈ closure domg := by
    intro z hz
    let e := EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + n))
    have hzE :
        e.symm z ∈
          (fun x : EuclideanSpace Real (Fin (m + n)) => (x : Fin (m + n) → ℝ)) ⁻¹' domcl := by
      simpa [e] using hz
    have hzEclosure :
        e.symm z ∈
          closure
            ((fun x : EuclideanSpace Real (Fin (m + n)) => (x : Fin (m + n) → ℝ)) ⁻¹' domg) :=
      domcl_subset_closure_domf (f := g) hF hzE
    have hpre :
        ((fun x : EuclideanSpace Real (Fin (m + n)) => (x : Fin (m + n) → ℝ)) ⁻¹' domg) =
          e.symm '' domg := by
      simpa [e, EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using
        (ContinuousLinearEquiv.image_eq_preimage_symm (e := e.symm) (s := domg)).symm
    have hzImageClosure : e.symm z ∈ closure (e.symm '' domg) := by
      simpa [hpre] using hzEclosure
    have himageClosure :
        e '' closure (e.symm '' domg) ⊆ closure (e '' (e.symm '' domg)) :=
      image_closure_subset_closure_image (h := e.continuous)
    have hzClosureImage : z ∈ closure (e '' (e.symm '' domg)) := by
      refine himageClosure ?_
      exact ⟨e.symm z, hzImageClosure, e.apply_symm_apply z⟩
    simpa using hzClosureImage
  intro u hu
  obtain ⟨x, hx⟩ := hu
  have hz_domcl : Fin.append u x ∈ domcl := by
    -- The finite section witness exactly says the packed point belongs to `dom (cl g)`.
    change Fin.append u x ∈
      effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) (convexFunctionClosure g)
    rw [effectiveDomain_eq]
    refine ⟨by simp, ?_⟩
    exact lt_top_iff_ne_top.mpr hx
  have hz_closure_domg : Fin.append u x ∈ closure domg := by
    exact hclosure (Fin.append u x) hz_domcl
  have hAclosure :
      A '' closure domg ⊆ closure (A '' domg) :=
    image_closure_subset_closure_image (h := by
      -- The first-coordinate projection is continuous.
      fun_prop)
  have hu_image_closure : u ∈ A '' closure domg := by
    refine ⟨Fin.append u x, hz_closure_domg, ?_⟩
    ext i
    simp [A]
  have hu_closure : u ∈ closure (A '' domg) := hAclosure hu_image_closure
  rw [← prefix_image_domain F]
  exact hu_closure

private lemma exists_translated_slice_ri
    {m n : ℕ} (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) {u : Fin m → ℝ}
    (hu : u ∈ euclideanRelativeInterior_fin m (primalDom F.1)) :
    ∃ x0 : Fin n → ℝ,
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + n))).symm (Fin.append (0 : Fin m → ℝ) x0) ∈
        euclideanRelativeInterior (m + n)
          (Set.image (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + n))).symm
            (effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ))
              (fun z => bifunctionGraphFunction F.1
                (z + Fin.append u 0)))) := by
  classical
  let g : (Fin (m + n) → ℝ) → EReal := bifunctionGraphFunction F.1
  let domg : Set (Fin (m + n) → ℝ) :=
    effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) g
  let e : EuclideanSpace Real (Fin (m + n)) ≃L[Real] (Fin (m + n) → ℝ) :=
    EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + n))
  let a : Fin (m + n) → ℝ := Fin.append u 0
  let aE : EuclideanSpace Real (Fin (m + n)) := e.symm a
  let T : EuclideanSpace Real (Fin (m + n)) ≃ᵃ[Real] EuclideanSpace Real (Fin (m + n)) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace Real (Fin (m + n))) (-aE)
  rcases
      exists_graph_ri_of_mem_primal_ri F.1 F.2 hu with
    ⟨x0, hx0ri⟩
  have hx0riE : e.symm (Fin.append u x0) ∈ euclideanRelativeInterior (m + n) (e.symm '' domg) := by
    -- Convert the packed relative-interior witness into Euclidean coordinates.
    exact
      (mem_euclideanRelativeInterior_fin_iff
        (n := m + n) (C := domg) (x := Fin.append u x0)).1 hx0ri
  have hT_apply : ∀ z : EuclideanSpace Real (Fin (m + n)), T z = z - aE := by
    -- The chosen affine equivalence is translation by `-a`.
    intro z
    simp [T, sub_eq_add_neg, add_comm]
  have himage :
      e.symm '' effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) (fun z => g (z + a)) =
        T '' (e.symm '' domg) := by
    -- Translating the argument by `a` translates the effective domain by `-a`.
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨e.symm (w + a), ?_, ?_⟩
      · exact ⟨w + a, by simpa [domg, effectiveDomain_eq] using hw, rfl⟩
      · apply e.injective
        simp [hT_apply, aE, e, sub_eq_add_neg]
    · rintro ⟨y, hy, rfl⟩
      rcases hy with ⟨w, hw, rfl⟩
      refine ⟨w - a, ?_, ?_⟩
      · simpa [domg, effectiveDomain_eq, sub_eq_add_neg]
          using hw
      · simp [hT_apply, aE, e, sub_eq_add_neg]
  have htranslated :
      e.symm (Fin.append (0 : Fin m → ℝ) x0) ∈
        euclideanRelativeInterior (m + n)
          (e.symm '' effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) (fun z => g (z + a))) := by
    have hriImage :
        euclideanRelativeInterior (m + n) (T '' (e.symm '' domg)) =
          T '' euclideanRelativeInterior (m + n) (e.symm '' domg) :=
      euclideanRelativeInterior_image_affineEquiv (n := m + n) (C := e.symm '' domg) (e := T)
    have hmemImage :
        T (e.symm (Fin.append u x0)) ∈
          euclideanRelativeInterior (m + n) (T '' (e.symm '' domg)) := by
      -- Translate the known `ri(dom g)` point by `-a`.
      rw [hriImage]
      exact ⟨e.symm (Fin.append u x0), hx0riE, rfl⟩
    have hmemImage' :
        T (e.symm (Fin.append u x0)) ∈
          euclideanRelativeInterior (m + n)
            (e.symm '' effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) (fun z => g (z + a))) := by
      simpa [himage] using hmemImage
    have happend_sub :
        Fin.append u x0 - a = Fin.append (0 : Fin m → ℝ) x0 := by
      ext i
      cases Nat.lt_or_ge i.1 m with
      | inl hi =>
          simp [a, Fin.append, Fin.addCases, hi, Pi.sub_apply]
      | inr hi =>
          let j : Fin n := ⟨i.1 - m, by omega⟩
          have hj' : Fin.natAdd m j = i := by
            ext
            simp [j]
            omega
          have hj : i = Fin.natAdd m j := hj'.symm
          rw [hj]
          simp [a, Fin.append, Pi.sub_apply]
    have hshift :
        T (e.symm (Fin.append u x0)) =
          e.symm (Fin.append (0 : Fin m → ℝ) x0) := by
      apply e.injective
      simpa [hT_apply, aE, e, sub_eq_add_neg, happend_sub]
    simpa [hshift] using hmemImage'
  refine ⟨x0, ?_⟩
  -- The translated packed point is exactly the precomposition witness required later.
  simpa [g, e] using htranslated

private lemma convexFunctionClosure_slice_eq
    {m n : ℕ} (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) {u : Fin m → ℝ}
    (hproper : ((∀ u x, F.1 u x ≠ ⊥) ∧ (∃ u x, F.1 u x ≠ ⊤)))
    (hu : u ∈ euclideanRelativeInterior_fin m (primalDom F.1)) :
    convexFunctionClosure (fun x : Fin n → ℝ =>
        bifunctionGraphFunction F.1 (Fin.append u x)) =
      fun x => convexFunctionClosure
        (bifunctionGraphFunction F.1) (Fin.append u x) := by
  let g : (Fin (m + n) → ℝ) → EReal :=
    bifunctionGraphFunction F.1
  let A : (Fin n → ℝ) →ₗ[ℝ] (Fin (m + n) → ℝ) :=
    { toFun := fun x => Fin.append (0 : Fin m → ℝ) x
      map_add' := by
        intro x y
        ext i
        cases Nat.lt_or_ge i.1 m with
        | inl hi =>
            simp [Fin.append, Fin.addCases, hi, Pi.add_apply]
        | inr hi =>
            let j : Fin n := ⟨i.1 - m, by omega⟩
            have hj' : Fin.natAdd m j = i := by
              ext
              simp [j]
              omega
            have hj : i = Fin.natAdd m j := hj'.symm
            rw [hj]
            simp [Pi.add_apply]
      map_smul' := by
        intro a x
        ext i
        cases Nat.lt_or_ge i.1 m with
        | inl hi =>
            simp [Fin.append, Fin.addCases, hi, Pi.smul_apply]
        | inr hi =>
            let j : Fin n := ⟨i.1 - m, by omega⟩
            have hj' : Fin.natAdd m j = i := by
              ext
              simp [j]
              omega
            have hj : i = Fin.natAdd m j := hj'.symm
            rw [hj]
            simp [Pi.smul_apply] }
  have hgproper :
      ProperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ)) g :=
    (properGraph_iff F.2).2 hproper
  rcases
      exists_translated_slice_ri
        (F := F) hu with
    ⟨x0, hx0ri⟩
  have hprecomp :
      convexFunctionClosure (fun x : Fin n → ℝ =>
          (fun z : Fin (m + n) → ℝ => g (z + Fin.append u 0)) (A x)) =
        fun x =>
          convexFunctionClosure (fun z : Fin (m + n) → ℝ => g (z + Fin.append u 0)) (A x) := by
    -- Apply the Chapter 2 precomposition theorem at the translated packed graph function.
    exact
      convexFunctionClosure_precomp_linearMap_eq
        (g := fun z : Fin (m + n) → ℝ => g (z + Fin.append u 0))
        (hgproper :=
          by simpa using properConvexFunctionOn_translate (-(Fin.append u 0)) hgproper)
        (A := A) ⟨x0, hx0ri⟩
  have htranslate :
      convexFunctionClosure (fun z : Fin (m + n) → ℝ => g (z + Fin.append u 0)) =
        fun z => convexFunctionClosure g (z + Fin.append u 0) :=
    convexFunctionClosure_translate (Fin.append u 0) g
  have hslice_eq :
      (fun x' : Fin n → ℝ => g (Fin.append u x')) =
        fun x' : Fin n → ℝ => (fun z : Fin (m + n) → ℝ => g (z + Fin.append u 0)) (A x') := by
    funext x'
    have hxEq :
        A x' + Fin.append u 0 = Fin.append u x' := by
      ext i
      cases Nat.lt_or_ge i.1 m with
      | inl hi =>
          simp [A, Fin.append, Fin.addCases, hi, Pi.add_apply]
      | inr hi =>
          let j : Fin n := ⟨i.1 - m, by omega⟩
          have hj' : Fin.natAdd m j = i := by
            ext
            simp [j]
            omega
          have hj : i = Fin.natAdd m j := hj'.symm
          rw [hj]
          rw [Pi.add_apply]
          rw [show A x' = Fin.append (0 : Fin m → ℝ) x' by rfl]
          simp [Fin.append]
    simp [hxEq]
  have hprecomp' :
      convexFunctionClosure (fun x : Fin n → ℝ => g (Fin.append u x)) =
        fun x => convexFunctionClosure (fun z : Fin (m + n) → ℝ => g (z + Fin.append u 0)) (A x) := by
    simpa [hslice_eq] using hprecomp
  -- Both sides are the same function after expanding the affine slice `x ↦ Fin.append u x`.
  funext x
  have hxEq :
      A x + Fin.append u 0 = Fin.append u x := by
    ext i
    cases Nat.lt_or_ge i.1 m with
    | inl hi =>
        simp [A, Fin.append, Fin.addCases, hi, Pi.add_apply]
    | inr hi =>
        let j : Fin n := ⟨i.1 - m, by omega⟩
        have hj' : Fin.natAdd m j = i := by
          ext
          simp [j]
          omega
        have hj : i = Fin.natAdd m j := hj'.symm
        rw [hj]
        rw [Pi.add_apply]
        rw [show A x = Fin.append (0 : Fin m → ℝ) x by rfl]
        simp [Fin.append]
  calc
    convexFunctionClosure (fun x' : Fin n → ℝ => g (Fin.append u x')) x
        = convexFunctionClosure (fun z : Fin (m + n) → ℝ => g (z + Fin.append u 0)) (A x) :=
          congrFun hprecomp' x
    _ = (fun z => convexFunctionClosure g (z + Fin.append u 0)) (A x) := by
          simp [htranslate]
    _ = convexFunctionClosure g (Fin.append u x) := by
          simp [hxEq]

private lemma graphClosure_section_eq_of_exists_bot
    {m n : ℕ} (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) (u : Fin m → ℝ)
    (hbot : ∃ x0 : Fin n → ℝ, F.1 u x0 = (⊥ : EReal)) :
    convexBifunctionClosure F.1 u =
      convexFunctionClosure (F.1 u) := by
  rcases hbot with ⟨x0, hx0bot⟩
  have hgraphClosure :
      convexFunctionClosure (bifunctionGraphFunction F.1) =
        (fun _ : Fin (m + n) → ℝ => (⊥ : EReal)) :=
    convexFunctionClosure_eq_bot_of_exists_bot
      (f := bifunctionGraphFunction F.1)
      ⟨Fin.append u x0, by
        simpa [bifunctionGraphFunction] using hx0bot⟩
  have hsectionClosure :
      convexFunctionClosure (F.1 u) = fun _ : Fin n → ℝ => (⊥ : EReal) :=
    convexFunctionClosure_eq_bot_of_exists_bot
      (f := F.1 u) ⟨x0, hx0bot⟩
  -- Evaluate both collapsed closures pointwise.
  funext x
  simp [convexBifunctionClosure, hgraphClosure, hsectionClosure]

/-- Above any relative-interior point of the primal domain of a nonproper
jointly Jensen-convex bifunction, some section value is bottom. -/
lemma exists_section_eq_bot_of_nonproper_on_ri
    {m n : ℕ} (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) {u : Fin m → ℝ}
    (hnotproper : ¬ ((∀ u x, F.1 u x ≠ ⊥) ∧ (∃ u x, F.1 u x ≠ ⊤)))
    (hu : u ∈ euclideanRelativeInterior_fin m (primalDom F.1)) :
    ∃ x0 : Fin n → ℝ, F.1 u x0 = (⊥ : EReal) := by
  let g : (Fin (m + n) → ℝ) → EReal := bifunctionGraphFunction F.1
  have hgconv :
      ConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ)) g := by
    exact F.2
  have hgimproper : ImproperConvexFunctionOn (Set.univ : Set (Fin (m + n) → ℝ)) g := by
    refine ⟨hgconv, ?_⟩
    intro hgproper
    exact hnotproper
      ((properGraph_iff F.2).1 hgproper)
  rcases
      exists_graph_ri_of_mem_primal_ri F.1 F.2 hu with
    ⟨x0, hx0ri⟩
  have hpreim :
      ((fun z : EuclideanSpace Real (Fin (m + n)) => (z : Fin (m + n) → ℝ)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) g) =
        (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + n))).symm ''
          effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) g := by
    simpa [EuclideanSpace.equiv, PiLp.coe_continuousLinearEquiv] using
      (ContinuousLinearEquiv.image_eq_preimage_symm
        (e := (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + n))).symm)
        (s := effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) g)).symm
  have hx0riE :
      (EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + n))).symm (Fin.append u x0) ∈
        euclideanRelativeInterior (m + n)
          ((fun z : EuclideanSpace Real (Fin (m + n)) => (z : Fin (m + n) → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) g) :=
    by
      have hx0riE' :=
        (mem_euclideanRelativeInterior_fin_iff
      (n := m + n)
      (C := effectiveDomain (Set.univ : Set (Fin (m + n) → ℝ)) g)
      (x := Fin.append u x0)).1 hx0ri
      simpa [hpreim] using hx0riE'
  have hbotPacked :
      g (Fin.append u x0) = (⊥ : EReal) := by
    -- Improper convex functions are `⊥` throughout the relative interior of their effective
    -- domain.
    simpa using
      improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain
        (f := g) hgimproper
        ((EuclideanSpace.equiv (𝕜 := Real) (ι := Fin (m + n))).symm (Fin.append u x0))
        hx0riE
  exact ⟨x0, by simpa [g, bifunctionGraphFunction] using hbotPacked⟩

private lemma graphClosure_section_and_marginal_eq_on_ri
    {m n : ℕ} (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    (∀ u ∈ euclideanRelativeInterior_fin m (primalDom F.1),
        convexBifunctionClosure F.1 u =
          convexFunctionClosure (F.1 u)) ∧
      (∀ u ∈ euclideanRelativeInterior_fin m (primalDom F.1),
        marginalValue (convexBifunctionClosure F.1) u =
          marginalValue F.1 u) := by
  have hSectionEq :
      ∀ u ∈ euclideanRelativeInterior_fin m (primalDom F.1),
        convexBifunctionClosure F.1 u =
          convexFunctionClosure (F.1 u) := by
    intro u hu
    by_cases hproper : ((∀ u x, F.1 u x ≠ ⊥) ∧ (∃ u x, F.1 u x ≠ ⊤))
    · -- In the proper branch, closure commutes with the affine slice of the packed graph.
      funext x
      have hslice :=
        congrFun
          (convexFunctionClosure_slice_eq
            (F := F) hproper hu) x
      simpa [convexBifunctionClosure,
        bifunctionGraphFunction] using hslice.symm
    · -- In the improper branch, a single `⊥` section value collapses both closures.
      exact
        graphClosure_section_eq_of_exists_bot F u
          (exists_section_eq_bot_of_nonproper_on_ri
            (F := F) hproper hu)
  constructor
  · exact hSectionEq
  · intro u hu
    have hsection :
        convexBifunctionClosure F.1 u =
          convexFunctionClosure (F.1 u) :=
      hSectionEq u hu
    -- Rewrite both perturbation infima using the already-established section equality.
    calc
      marginalValue (convexBifunctionClosure F.1) u
          = iInf (fun x : Fin n → ℝ =>
              convexBifunctionClosure F.1 u x) := by
              rw [marginalValue, sInf_range]
      _ = iInf (fun x : Fin n → ℝ => convexFunctionClosure (F.1 u) x) := by
              simp [hsection]
      _ = iInf (fun x : Fin n → ℝ => F.1 u x) := by
              symm
              exact iInf_convexFunctionClosure_eq (f := F.1 u)
      _ = marginalValue F.1 u := by
              rw [marginalValue, sInf_range]

/-- Above the relative interior of the primal domain, the graph closure agrees
with sectionwise closure and preserves the marginal infimum. For a proper
bifunction its primal domain lies between the original domain and its closure. -/
theorem graphClosure_section_marginal_and_domain
    (F : {F : (Fin m → ℝ) → (Fin n → ℝ) → EReal // ConvexBifunction F}) :
    (∀ u ∈ euclideanRelativeInterior_fin m (primalDom F.1),
      convexBifunctionClosure F.1 u = convexFunctionClosure (F.1 u)) ∧
    (∀ u ∈ euclideanRelativeInterior_fin m (primalDom F.1),
      marginalValue (convexBifunctionClosure F.1) u = marginalValue F.1 u) ∧
    (((∀ u x, F.1 u x ≠ ⊥) ∧ (∃ u x, F.1 u x ≠ ⊤)) →
      primalDom F.1 ⊆ primalDom (convexBifunctionClosure F.1) ∧
      primalDom (convexBifunctionClosure F.1) ⊆ closure (primalDom F.1)) := by
  have h := graphClosure_section_and_marginal_eq_on_ri F
  refine ⟨h.1, h.2, fun hp => ⟨?_, graphClosure_domain_subset_closure F.1
    ((properGraph_iff F.2).2 hp)⟩⟩
  rintro u ⟨x, hx⟩
  refine ⟨x, ne_top_of_le_ne_top hx ?_⟩
  simpa [convexBifunctionClosure, bifunctionGraphFunction] using
    convexFunctionClosure_le_self (f := bifunctionGraphFunction F.1) (Fin.append u x)

end Bifunction
