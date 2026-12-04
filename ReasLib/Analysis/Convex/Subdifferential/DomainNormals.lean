/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Jensen
public import ReasLib.Analysis.Convex.NormalCone
public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import ReasLib.Analysis.Convex.Subdifferential.Inequality
public import ReasLib.LinearAlgebra.Matrix.Dual
import ReasLib.Analysis.Convex.HyperplaneSeparation
import ReasLib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Sequences
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate

/-! Coordinate normals to the effective domain of an extended-real convex function. -/

@[expose] public section

open Set ReasLib
open scoped Topology

namespace ERealConvex

/-- The coordinate normal cone to the effective domain is trivial at an interior point. -/
lemma domainNormalPreimage_eq_zero_of_interior
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    {x : Fin n → Real}
    (hx : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    ((dotProductEquiv Real (Fin n)) ⁻¹'
        normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x) =
      ({0} : Set (Fin n → Real)) := by
  let domf : Set (Fin n → Real) := effectiveDomain (Set.univ : Set (Fin n → Real)) f
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hdomConv : Convex Real domf :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f) hfConv
  ext v
  constructor
  · intro hv
    rw [Set.mem_preimage] at hv
    have hxStep :
        ∀ y : Fin n → Real, ∃ ε > (0 : Real), x + ε • y ∈ domf := by
      exact
        (hdomConv.mem_interior_iff_forall_exists_pos_add_smul_mem (z := x)).1 hx
    rcases hxStep v with ⟨ε, hε, hplus⟩
    have hnonpos :
        (ε : Real) * (v ⬝ᵥ v) ≤ 0 := by
      -- Evaluating the normal inequality at the forward interior point controls `‖v‖²`.
      simpa [domf, dotProductEquiv_apply_apply, smul_eq_mul, sub_eq_add_neg] using
        (mem_normal_cone_iff.1 hv).2 (x + ε • v) hplus
    have hsqZero : v ⬝ᵥ v = 0 := by
      have hsqNonneg : 0 ≤ v ⬝ᵥ v := by
        unfold dotProduct
        exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
      nlinarith
    -- Zero self-dot-product forces the vector itself to vanish.
    simpa [Set.mem_singleton_iff] using dotProduct_self_eq_zero.mp hsqZero
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    rw [Set.mem_preimage]
    refine (mem_normal_cone_iff).2 ?_
    constructor
    · exact interior_subset hx
    · intro z hz
      -- The zero vector satisfies the normal inequality trivially.
      simp [hv]

/-- Adding a domain normal to a coordinate supporting slope preserves the supporting inequality. -/
lemma add_domainNormal_mem_subgradientPreimage
    {n : Nat} (f : (Fin n → Real) → EReal)
    (_hf : IsJensenProperConvex f)
    (_hdom : (interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).Nonempty)
    {x u v : Fin n → Real}
    (_hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hu : u ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x))
    (hv :
      v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
        normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x)) :
    u + v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) := by
  change dotProductEquiv ℝ (Fin n) (u + v) ∈ subgradientInequalitySet f x
  refine mem_subgradientInequalitySet.mpr ?_
  intro z
  by_cases hz : z ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
  · have hvz := (mem_normal_cone_iff.mp hv).2 z hz
    have huz := mem_subgradientInequalitySet.mp hu z
    have hle : (dotProductEquiv ℝ (Fin n) (u + v)) (z - x) ≤
        (dotProductEquiv ℝ (Fin n) u) (z - x) := by
      simp only [map_add, LinearMap.add_apply]
      linarith
    exact (add_le_add_right (EReal.coe_le_coe_iff.mpr hle) (f x)).trans huz
  · have hzTop : f z = ⊤ := by
      by_contra hzTop
      apply hz
      rw [effectiveDomain_eq]
      simp [lt_top_iff_ne_top, hzTop]
    rw [hzTop]
    exact le_top

/-- A coordinate domain normal is a recession direction of the supporting slopes at the same point. -/
lemma domainNormal_mem_recessionCone_subgradientPreimage
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hdom : (interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).Nonempty)
    {x v : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hv :
      v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
        normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x)) :
    v ∈ Set.rayRecessionCone ℝ (((dotProductEquiv Real (Fin n)) ⁻¹' subgradientInequalitySet f x) : Set
      (Fin n → Real)) := by
  intro u hu t ht
  have htv :
      t • v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
        normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x) := by
    rw [Set.mem_preimage] at hv ⊢
    rcases (mem_normal_cone_iff.1 hv) with ⟨hxDom, hvIneq⟩
    refine (mem_normal_cone_iff).2 ?_
    constructor
    · exact hxDom
    · intro z hz
      have hscaled :
          t * dotProduct v (z - x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ht (hvIneq z hz)
      simpa [dotProductEquiv_apply_apply, dotProduct_smul, smul_eq_mul, mul_comm,
        mul_left_comm, mul_assoc] using hscaled
  exact
    add_domainNormal_mem_subgradientPreimage
      (f := f) hf hdom hx hu htv

/-- A direction strictly negative on all nonzero domain normals enters the interior of the effective domain. -/
lemma exists_pos_step_interior_of_strict_domainNormals
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : IsJensenProperConvex f)
    (hdom : (interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)).Nonempty)
    {x y : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hyStrict :
      ∀ v ∈ ((dotProductEquiv Real (Fin n)) ⁻¹'
          normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x),
        v ≠ 0 → dotProduct v y < 0) :
    ∃ t : Real, 0 < t ∧
      x + t • y ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f) := by
  let domf : Set (Fin n → Real) := effectiveDomain (Set.univ : Set (Fin n → Real)) f
  let S : Set (Fin n → Real) :=
    {u | ∃ t : Real, 0 < t ∧ x + t • u ∈ interior domf}
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → Real)) f :=
    ReasLib.properConvexFunctionOn_univ_of_jensen (f := f) hf
  have hfConv : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hdomConv : Convex Real domf :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → Real))) (f := f) hfConv
  have hIntConv : Convex Real (interior domf) := hdomConv.interior
  let Scone : ConvexCone ℝ (Fin n → Real) :=
    { carrier := S
      smul_mem' := by
        intro c hc u hu
        rcases hu with ⟨t, ht, htu⟩
        refine ⟨t / c, div_pos ht hc, ?_⟩
        have hEq : x + (t / c) • (c • u) = x + t • u := by
          calc
            x + (t / c) • (c • u) = x + ((t / c) * c) • u := by rw [smul_smul]
            _ = x + t • u := by
              congr 1
              field_simp [hc.ne']
        exact hEq.symm ▸ htu
      add_mem' := by
        intro u hu v hv
        rcases hu with ⟨tu, htu, huInt⟩
        rcases hv with ⟨tv, htv, hvInt⟩
        refine ⟨tu * tv / (tu + tv), by positivity, ?_⟩
        have hsum_ne : tu + tv ≠ 0 := by linarith
        have hAlpha_nonneg : 0 ≤ tv / (tu + tv) := by positivity
        have hBeta_nonneg : 0 ≤ tu / (tu + tv) := by positivity
        have hAlphaBeta :
            tv / (tu + tv) + tu / (tu + tv) = 1 := by
          field_simp [hsum_ne]
          ring
        have hcombo :
            x + (tu * tv / (tu + tv)) • (u + v) =
              (tv / (tu + tv)) • (x + tu • u) +
                (tu / (tu + tv)) • (x + tv • v) := by
          ext i
          simp [Pi.add_apply, Pi.smul_apply]
          field_simp [hsum_ne]
          ring
        rw [hcombo]
        have hSeg :
            (tv / (tu + tv)) • (x + tu • u) + (tu / (tu + tv)) • (x + tv • v) ∈
              segment ℝ (x + tv • v) (x + tu • u) := by
          refine ⟨tu / (tu + tv), tv / (tu + tv), hBeta_nonneg, hAlpha_nonneg, ?_, ?_⟩
          · simpa [add_comm] using hAlphaBeta
          · simp [add_comm, add_assoc]
        exact hIntConv.segment_subset hvInt huInt hSeg }
  have hSconv : Convex Real S := Scone.convex
  have hSne : S.Nonempty := by
    rcases hdom with ⟨z, hz⟩
    refine ⟨z - x, ?_⟩
    refine ⟨1, by norm_num, ?_⟩
    simpa [domf]
  by_cases hyS : y ∈ S
  · simpa [S] using hyS
  · rcases
      cor11_5_2_exists_hyperplaneSeparatesProperly_point
        (n := n) (C := S) (a := y) hSne hSconv hyS with
      ⟨H, hsep⟩
    rcases hyperplaneSeparatesProperly_oriented n H ({y} : Set (Fin n → Real)) S hsep with
      ⟨b, β, hb0, _hH, hyβ, hSβ, _hnot⟩
    have hβle : β ≤ y ⬝ᵥ b := hyβ y (by simp)
    have hzeroClosure : (0 : Fin n → Real) ∈ closure S := by
      rcases hSne with ⟨u0, hu0⟩
      let zSeq : ℕ → Fin n → Real := fun i ↦ (1 / ((i : Real) + 1)) • u0
      have hzMem : ∀ i : ℕ, zSeq i ∈ S := by
        intro i
        rcases hu0 with ⟨t, ht, huInt⟩
        refine ⟨t * ((i : Real) + 1), by positivity, ?_⟩
        have hi1 : ((i : Real) + 1) ≠ 0 := by positivity
        have hEq :
          x + (t * ((i : Real) + 1)) • zSeq i =
              x + (t * ((i : Real) + 1)) • ((1 / ((i : Real) + 1)) • u0) := by
                rfl
        have hEq' :
            x + (t * ((i : Real) + 1)) • zSeq i = x + t • u0 := by
          calc
            x + (t * ((i : Real) + 1)) • zSeq i =
                x + (t * ((i : Real) + 1)) • ((1 / ((i : Real) + 1)) • u0) := hEq
            _ = x + ((t * ((i : Real) + 1)) * (1 / ((i : Real) + 1))) • u0 := by
                  rw [smul_smul]
            _ = x + t • u0 := by
                  congr 1
                  field_simp [hi1]
        exact hEq'.symm ▸ huInt
      have hzTendsto :
          Filter.Tendsto zSeq Filter.atTop (nhds (0 : Fin n → Real)) := by
        have hInvTendsto :
            Filter.Tendsto (fun i : ℕ ↦ (((i : Real) + 1)⁻¹)) Filter.atTop (nhds 0) := by
          simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hScaleTendsto :
            Filter.Tendsto (fun i : ℕ ↦ 1 / ((i : Real) + 1)) Filter.atTop (nhds 0) := by
          simpa [div_eq_mul_inv] using hInvTendsto
        have hContSmul : Continuous fun t : Real ↦ t • u0 := by
          fun_prop
        simpa only [zSeq, Function.comp_def, zero_smul] using hContSmul.continuousAt.tendsto.comp hScaleTendsto
      have hzClosure :
          ∀ᶠ i in Filter.atTop, zSeq i ∈ closure S := by
        refine Filter.Eventually.of_forall ?_
        intro i
        exact subset_closure (hzMem i)
      exact isClosed_closure.mem_of_tendsto hzTendsto hzClosure
    let Tβ : Set (Fin n → Real) := {u : Fin n → Real | u ⬝ᵥ b ≤ β}
    have hTβclosed : IsClosed Tβ := by
      have hcont : Continuous fun u : Fin n → Real ↦ u ⬝ᵥ b := by
        fun_prop
      simpa [Tβ] using isClosed_le hcont continuous_const
    have hSsubTβ : S ⊆ Tβ := by
      intro u hu
      exact hSβ u hu
    have hzeroTβ : (0 : Fin n → Real) ∈ Tβ :=
      (hTβclosed.closure_subset_iff.2 hSsubTβ) hzeroClosure
    have hβnonneg : 0 ≤ β := by
      simpa [Tβ] using hzeroTβ
    have hpolar : ∀ u ∈ S, u ⬝ᵥ b ≤ 0 := by
      intro u hu
      by_contra hupos
      have hu_pos : 0 < u ⬝ᵥ b := lt_of_not_ge hupos
      let c : Real := β / (u ⬝ᵥ b) + 1
      have hc_pos : 0 < c := by
        dsimp [c]
        positivity
      have hcu : c • u ∈ S := by
        rcases hu with ⟨t, ht, huInt⟩
        refine ⟨t / c, div_pos ht hc_pos, ?_⟩
        have hEq : x + (t / c) • (c • u) = x + t • u := by
          calc
            x + (t / c) • (c • u) = x + ((t / c) * c) • u := by rw [smul_smul]
            _ = x + t • u := by
              congr 1
              field_simp [hc_pos.ne']
        exact hEq.symm ▸ huInt
      have hcIneq : (c • u) ⬝ᵥ b ≤ β := hSβ (c • u) hcu
      have hcIneq' : c * (u ⬝ᵥ b) ≤ β := by
        simpa [c, smul_eq_mul] using hcIneq
      dsimp [c] at hcIneq'
      have huLt : β < (β / (u ⬝ᵥ b) + 1) * (u ⬝ᵥ b) := by
        calc
          β < β + u ⬝ᵥ b := by linarith
          _ = (β / (u ⬝ᵥ b) + 1) * (u ⬝ᵥ b) := by
                field_simp [hu_pos.ne']
      linarith
    have hbNormal :
        b ∈ ((dotProductEquiv Real (Fin n)) ⁻¹' normal_cone domf x) := by
      rw [Set.mem_preimage]
      refine (mem_normal_cone_iff).2 ?_
      constructor
      · simpa [domf] using hx
      · intro z hz
        let T0 : Set (Fin n → Real) := {w | w ⬝ᵥ b ≤ x ⬝ᵥ b}
        have hT0closed : IsClosed T0 := by
          have hcont : Continuous fun w : Fin n → Real ↦ w ⬝ᵥ b := by
            fun_prop
          simpa [T0] using isClosed_le hcont continuous_const
        have hIntSubset : interior domf ⊆ T0 := by
          intro w hw
          have hwDir : w - x ∈ S := by
            refine ⟨1, by norm_num, ?_⟩
            simpa [domf] using hw
          have hwPolar := hpolar (w - x) hwDir
          simpa [T0, sub_dotProduct] using hwPolar
        have hzClosure : z ∈ closure (interior domf) := by
          rw [hdomConv.closure_interior_eq_closure_of_nonempty_interior hdom]
          exact subset_closure hz
        have hzInT : z ∈ T0 := (hT0closed.closure_subset_iff.2 hIntSubset) hzClosure
        simpa [T0, dotProduct_sub, dotProduct_comm] using hzInT
    have hyNonneg : 0 ≤ dotProduct b y := by
      have : 0 ≤ y ⬝ᵥ b := le_trans hβnonneg hβle
      simpa [dotProduct_comm] using this
    have hyNeg : dotProduct b y < 0 := hyStrict b hbNormal hb0
    linarith

/-- At a point of the effective domain, the support of the coordinate normal cone to
that domain equals the extended indicator of its negative polar, given by the raw
nonpositive pairing inequalities. -/
theorem domainNormal_support_eq_polarIndicator
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {x : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f) :
    let K : Set (Fin n → Real) :=
      ((dotProductEquiv Real (Fin n)) ⁻¹'
        normal_cone (effectiveDomain (Set.univ : Set (Fin n → Real)) f) x)
    SupportFunction.coordinate K =
      extendedIndicator {y : Fin n → Real | ∀ v ∈ K, dotProduct v y ≤ 0} := by
  intro K
  let Kcone : ConvexCone ℝ (Fin n → Real) :=
    { carrier := K
      smul_mem' := by
        intro c hc v hv
        rw [Set.mem_preimage] at hv ⊢
        refine (mem_normal_cone_iff).2 ?_
        rcases (mem_normal_cone_iff.1 hv) with ⟨hxDom, hvIneq⟩
        constructor
        · exact hxDom
        · intro z hz
          have hvScaled :
              c * dotProduct v (z - x) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (hvIneq z hz)
          simpa [dotProductEquiv_apply_apply, dotProduct_smul, smul_eq_mul,
            mul_comm, mul_left_comm, mul_assoc] using hvScaled
      add_mem' := by
        intro u hu v hv
        rw [Set.mem_preimage] at hu hv ⊢
        refine (mem_normal_cone_iff).2 ?_
        rcases (mem_normal_cone_iff.1 hu) with ⟨hxDom, huIneq⟩
        rcases (mem_normal_cone_iff.1 hv) with ⟨_hxDom', hvIneq⟩
        constructor
        · exact hxDom
        · intro z hz
          have hsum :
              dotProduct u (z - x) + dotProduct v (z - x) ≤ 0 :=
            add_nonpos (huIneq z hz) (hvIneq z hz)
          simpa [dotProductEquiv_apply_apply, dotProduct_add] using hsum }
  have hKne : (K : Set (Fin n → Real)).Nonempty := by
    refine ⟨0, ?_⟩
    rw [Set.mem_preimage]
    refine (mem_normal_cone_iff).2 ?_
    constructor
    · exact hx
    · intro z hz
      -- The zero covector satisfies the normal inequality trivially.
      simp
  have hPolar :
      (PointedCone.dual (-dotProductBilin ℝ ℝ) (Kcone : Set (Fin n → ℝ)) :
        Set (Fin n → ℝ)) = {y | ∀ v ∈ K, dotProduct v y ≤ 0} := by
    ext y
    exact PointedCone.mem_negDotProduct_dual_iff
  rw [← hPolar]
  exact SupportFunction.coordinate_convexCone_eq_polarIndicator Kcone hKne

end ERealConvex
