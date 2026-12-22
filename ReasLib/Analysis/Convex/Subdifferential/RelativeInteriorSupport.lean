/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subdifferential.DirectionalClosure
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.Analysis.Convex.SubdifferentialExistence
import ReasLib.Analysis.Convex.Topology
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
import ReasLib.Data.EReal.PositiveScaling

/-!
# Directional derivatives on the relative interior

For a proper convex function on a finite real coordinate space, the
subdifferential is nonempty at each relative-interior point of the effective
domain. There the right directional derivative is closed and proper and
equals the support function of the subdifferential.

The subdifferential is empty outside the effective domain. It is nonempty
and bounded exactly on the ordinary interior, where all directional
derivatives are finite. At any point of the effective domain, the support
formula also holds in directions whose positive rays reach the interior.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

public section

/-- At a relative-interior point of the effective domain of a proper convex
function, the upper directional derivative is the coordinate support of its
supporting slopes. -/
theorem upperDirectionalDerivativeAt_eq_support_of_mem_ri {n : ℕ}
    (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn Set.univ f) {x : Fin n → ℝ}
    (hx : x ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ f))
    (d : Fin n → ℝ) :
    upperDirectionalDerivativeAt f x d =
      SupportFunction.coordinate ((dotProductEquiv ℝ (Fin n)) ⁻¹'
        subgradientInequalitySet f x) d := by
  let D := upperDirectionalDerivativeAt f x
  let C := effectiveDomain Set.univ f
  have hconv : is_convex_function f :=
    (convexFunctionOn_univ_iff_is_convex_function _).1 hf.1
  have hxri : x ∈ intrinsicInterior ℝ C := by
    simpa [C, euclideanRelativeInterior_fin_eq_intrinsicInterior] using hx
  have hxdom : x ∈ C := intrinsicInterior_subset hxri
  have hfinite : f x ≠ ⊤ ∧ f x ≠ ⊥ :=
    ⟨mem_effectiveDomain_imp_ne_top hxdom, hf.2.2 x (Set.mem_univ _)⟩
  obtain ⟨hquot, hpos, hDconv, hzero, _⟩ :=
    convex_directionalDerivative_monotone_exists_and_sublinear f hf.1 x hfinite
  have hxri' : x ∈ intrinsicInterior ℝ (effective_domain f) := by
    simpa [C, effectiveDomain_univ_eq_effective_domain] using hxri
  obtain ⟨g, hg⟩ := subdifferential_nonempty_at_relativeInterior_point f x hconv hxri'
  have hg' : g ∈ subgradientInequalitySet f x :=
    (mem_subdifferential_iff_mem_inequalitySet.mp hg).2
  have hDproper : ProperConvexFunctionOn Set.univ D := by
    refine ⟨hDconv, ⟨(0, 0), mem_epigraph_univ_iff.mpr (by simp [D, hzero])⟩, ?_⟩
    intro y _ hy
    have hle := le_upperDirectionalDerivative_of_mem_subdifferential f hf g hg' y
    exact (EReal.bot_lt_coe (g y)).not_ge (hy ▸ hle)
  have hstep (y : Fin n → ℝ) :
      y ∈ effectiveDomain Set.univ D ↔ ∃ t : ℝ, 0 < t ∧ x + t • y ∈ C := by
    have hq (t : ℝ) (ht : 0 < t) :
        directionalDifferenceQuotientAt f x y t < ⊤ ↔ x + t • y ∈ C := by
      have hxc := EReal.coe_toReal hfinite.1 hfinite.2
      by_cases hz : f (x + t • y) = ⊤
      · have hqtop : directionalDifferenceQuotientAt f x y t = ⊤ := by
          rw [directionalDifferenceQuotientAt, hz, ← hxc]
          simpa using EReal.top_div_of_pos_ne_top
            (show (0 : EReal) < (t : EReal) by exact_mod_cast ht) (EReal.coe_ne_top t)
        simp [C, effectiveDomain_eq, hz, hqtop]
      · have hzc := EReal.coe_toReal hz (hf.2.2 _ (Set.mem_univ _))
        have hqfin : directionalDifferenceQuotientAt f x y t < ⊤ := by
          rw [directionalDifferenceQuotientAt, ← hxc, ← hzc, ← EReal.coe_sub,
            ← EReal.coe_div]
          exact EReal.coe_lt_top _
        simp [hqfin, C, effectiveDomain_eq, lt_top_iff_ne_top, hz]
    rw [effectiveDomain_eq]
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    change upperDirectionalDerivativeAt f x y < ⊤ ↔ _
    rw [(hquot y).2.2, sInf_lt_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
      exact ⟨t, ht, (hq t ht).1 h⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨_, ⟨t, ht, rfl⟩, (hq t ht).2 h⟩
  let A := affineSpan ℝ C
  have hDom : effectiveDomain Set.univ D = (A.direction : Set (Fin n → ℝ)) := by
    obtain ⟨hxA, ε, hε, hball⟩ := mem_intrinsicInterior_iff_closedBall_inter_affineSpan_subset.mp hxri
    ext y
    rw [hstep]
    constructor
    · rintro ⟨t, ht, hy⟩
      have hty : t • y ∈ A.direction := by
        simpa using A.vsub_mem_direction (subset_affineSpan ℝ C hy) hxA
      have h := A.direction.smul_mem t⁻¹ hty
      simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using h
    · intro hy
      let t : ℝ := ε / (‖y‖ + 1)
      have hden : 0 < ‖y‖ + 1 := by positivity
      have ht : 0 < t := div_pos hε hden
      refine ⟨t, ht, hball ⟨?_, ?_⟩⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht]
        change ε / (‖y‖ + 1) * ‖y‖ ≤ ε
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith
      · simpa [add_comm] using A.vadd_mem_of_mem_direction (A.direction.smul_mem t hy) hxA
  have hcl := convexFunctionClosure_eq_of_affine_effectiveDomain hDproper
    (by rw [hDom]; exact isAffineSet_of_submodule n A.direction)
  have hsupport := (ERealConvex.directional_subdiff_closure f hf.1 x hfinite).2.2
  rw [ERealConvex.coordinateSupport_subdiff, ← hsupport]
  exact congrFun hcl.symm d

namespace ERealConvex

/-- At an interior point of the effective domain of a proper convex function,
all upper directional derivatives are finite from above. -/
lemma directional_ne_top_of_mem_interior
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) (x : Fin n → ℝ)
    (hxInt : x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) :
    ∀ y : Fin n → ℝ, upperDirectionalDerivativeAt f x y ≠ (⊤ : EReal) := by
  have hf : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hdomConv :
      Convex ℝ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hf
  have hxDom : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f :=
    interior_subset hxInt
  have hxFinite : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal) := by
    exact ⟨mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hxDom,
      hproper.2.2 x (by simp)⟩
  intro y
  rcases
      (hdomConv.mem_interior_iff_forall_exists_pos_add_smul_mem (z := x)).1 hxInt y with
    ⟨ε, hε, hεDom⟩
  rcases convex_directionalDerivative_monotone_exists_and_sublinear f hf x hxFinite with
    ⟨hdir, _hpos, _hconv, _hzero, _hsymm⟩
  have hQ_bdd :
      BddBelow ((Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x y t) := by
    refine ⟨⊥, ?_⟩
    intro q hq
    simp
  have hquot_ne_top : f (x + ε • y) ≠ (⊤ : EReal) :=
    mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hεDom
  have hquot_lt_top :
      directionalDifferenceQuotientAt f x y ε < (⊤ : EReal) := by
    have hquot_ne_top' : directionalDifferenceQuotientAt f x y ε ≠ (⊤ : EReal) := by
      have hnum_ne_top : f (x + ε • y) - f x ≠ (⊤ : EReal) := by
        rw [sub_eq_add_neg]
        exact EReal.add_ne_top hquot_ne_top (by simpa using hxFinite.2)
      intro htop
      have hnum_eq : f (x + ε • y) - f x = (⊤ : EReal) := by
        have hmul :=
          (EReal.div_eq_iff (a := (⊤ : EReal)) (b := (ε : EReal))
            (c := f (x + ε • y) - f x) (by simp) (by simp)
            (by exact_mod_cast hε.ne')).1 htop
        simpa using hmul.trans (EReal.top_mul_of_pos (by exact_mod_cast hε))
      exact hnum_ne_top hnum_eq
    exact lt_top_iff_ne_top.mpr hquot_ne_top'
  have hle :
      upperDirectionalDerivativeAt f x y ≤ directionalDifferenceQuotientAt f x y ε := by
    rw [(hdir y).2.2]
    exact csInf_le hQ_bdd ⟨ε, hε, rfl⟩
  exact ne_of_lt (lt_of_le_of_lt hle hquot_lt_top)

/-- A finite point of a convex function is interior to its effective domain
if its upper directional derivative never takes the value `⊤`. -/
private lemma mem_interior_of_directional_ne_top
    {n : ℕ} (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (hfiniteTop : ∀ y : Fin n → ℝ, upperDirectionalDerivativeAt f x y ≠ (⊤ : EReal)) :
    x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) := by
  have hdomConv :
      Convex ℝ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hf
  apply
    (hdomConv.mem_interior_iff_forall_exists_pos_add_smul_mem (z := x)).2
  intro y
  rcases convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx with
    ⟨hdir, _hpos, _hconv, _hzero, _hsymm⟩
  let Q : Set EReal :=
    (Set.Ioi (0 : ℝ)).image fun t : ℝ => directionalDifferenceQuotientAt f x y t
  have hQ_nonempty : Q.Nonempty := by
    refine ⟨directionalDifferenceQuotientAt f x y 1, ?_⟩
    exact ⟨1, by norm_num, rfl⟩
  have hsInf_lt_top : sInf Q < (⊤ : EReal) := by
    rw [← (hdir y).2.2]
    exact lt_top_iff_ne_top.mpr (hfiniteTop y)
  rcases exists_lt_of_csInf_lt hQ_nonempty hsInf_lt_top with ⟨q, hqQ, hq_lt_top⟩
  rcases hqQ with ⟨t, ht, rfl⟩
  have ht' : 0 < t := ht
  have hxt_ne_top : f (x + t • y) ≠ (⊤ : EReal) := by
    intro htop
    have : directionalDifferenceQuotientAt f x y t = (⊤ : EReal) := by
      rw [directionalDifferenceQuotientAt, htop]
      simpa [hx.1] using (EReal.top_div_of_pos_ne_top (by exact_mod_cast ht') (by simp))
    exact this.not_lt hq_lt_top
  refine ⟨t, ht', ?_⟩
  simpa [effectiveDomain_eq] using (lt_top_iff_ne_top.mpr hxt_ne_top)

/-- At a relative-interior point of the effective domain of a proper convex function,
supporting slopes exist and the upper directional derivative is closed proper convex,
agrees with its closure, and equals the support function of the slopes. -/
lemma directional_regularity_of_mem_ri
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) (x : Fin n → ℝ)
    (hxri : x ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) :
    Set.Nonempty (subgradientInequalitySet f x) ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (upperDirectionalDerivativeAt f x) ∧
      ERealFunction.ClosedConvexFunction (upperDirectionalDerivativeAt f x) ∧
      convexFunctionClosure (upperDirectionalDerivativeAt f x) =
        upperDirectionalDerivativeAt f x ∧
      ∀ y : Fin n → ℝ,
        upperDirectionalDerivativeAt f x y = subdifferentialSupportAt f x y := by
  have hconv : is_convex_function f :=
    (convexFunctionOn_univ_iff_is_convex_function _).1 hproper.1
  have hxri' : x ∈ intrinsicInterior ℝ (effective_domain f) := by
    simpa only [euclideanRelativeInterior_fin_eq_intrinsicInterior,
      effectiveDomain_univ_eq_effective_domain] using hxri
  obtain ⟨g, hg⟩ := subdifferential_nonempty_at_relativeInterior_point f x hconv hxri'
  have hsub : (subgradientInequalitySet f x).Nonempty :=
    ⟨g, (mem_subdifferential_iff_mem_inequalitySet.mp hg).2⟩
  have hDproper := directional_proper_of_subdiff_nonempty f hproper x hsub
  have hDirEq (y : Fin n → ℝ) :
      upperDirectionalDerivativeAt f x y = subdifferentialSupportAt f x y :=
    (upperDirectionalDerivativeAt_eq_support_of_mem_ri f hproper hxri y).trans
      (coordinateSupport_subdiff f x y)
  have hclosureEq := (directional_subdiff_closure f hproper.1 x
    (finiteAt_of_subdiff_nonempty f hproper x hsub)).2.2
  have hclEq : convexFunctionClosure (upperDirectionalDerivativeAt f x) =
      upperDirectionalDerivativeAt f x :=
    hclosureEq.trans (funext hDirEq).symm
  have hDclosed :=
    (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri hDproper).1.1
  rw [hclEq] at hDclosed
  exact ⟨hsub, hDproper, hDclosed, hclEq, hDirEq⟩

/-- For a proper convex function on a finite real coordinate space, the set of supporting
slopes is empty off the effective domain. On the relative interior, the slope set is
nonempty and the upper directional derivative is proper convex, agrees with its closure,
and equals the slope support function. The slope set is nonempty and bounded in
dot-product coordinates exactly on the interior of the effective domain, where every
upper directional derivative is finite. -/
theorem subdifferential_domain_spec
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) (x : Fin n → ℝ) :
    (x ∉ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f →
      subgradientInequalitySet f x = ∅) ∧
    (x ∈ euclideanRelativeInterior_fin n
        (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) →
      Set.Nonempty (subgradientInequalitySet f x) ∧
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (upperDirectionalDerivativeAt f x) ∧
        convexFunctionClosure (upperDirectionalDerivativeAt f x) = upperDirectionalDerivativeAt f x ∧
        ∀ y : Fin n → ℝ,
          upperDirectionalDerivativeAt f x y = subdifferentialSupportAt f x y) ∧
    (((Set.Nonempty (subgradientInequalitySet f x) ∧
          Bornology.IsBounded ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)) ↔
        x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) ∧
      (x ∈ interior (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) →
        ∀ y : Fin n → ℝ,
          upperDirectionalDerivativeAt f x y ≠ (⊤ : EReal) ∧
            upperDirectionalDerivativeAt f x y ≠ (⊥ : EReal))) := by
  have hri (hx : x ∈ interior (effectiveDomain Set.univ f)) :
      x ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ f) := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior hx
  refine ⟨subdiff_eq_empty_off_domain f hproper x, ?_, ?_, ?_⟩
  · intro hxri
    obtain ⟨hsub, hDproper, _, hclEq, hDirEq⟩ :=
      directional_regularity_of_mem_ri f hproper x hxri
    exact ⟨hsub, hDproper, hclEq, hDirEq⟩
  · constructor
    · rintro ⟨hsub, hCbd⟩
      exact mem_interior_of_directional_ne_top f hproper.1 x
        (finiteAt_of_subdiff_nonempty f hproper x hsub)
        (directional_ne_top_of_bounded_subdiff f hproper x hsub hCbd)
    · intro hxInt
      obtain ⟨hsub, hDproper, _, _, hDirEq⟩ :=
        directional_regularity_of_mem_ri f hproper x (hri hxInt)
      refine ⟨hsub, SupportFunction.isBounded_of_coordinate_finite ?_⟩
      intro y
      rw [coordinateSupport_subdiff, ← hDirEq]
      exact ⟨directional_ne_top_of_mem_interior f hproper x hxInt y,
        hDproper.2.2 y (Set.mem_univ y)⟩
  · intro hxInt y
    obtain ⟨_, hDproper, _, _, _⟩ := directional_regularity_of_mem_ri f hproper x (hri hxInt)
    exact ⟨directional_ne_top_of_mem_interior f hproper x hxInt y,
      hDproper.2.2 y (Set.mem_univ y)⟩

/-- The support of the subdifferential equals the derivative in any direction whose
positive ray reaches the interior of the effective domain. -/
theorem subdiffSupport_eq_directional_of_ray_enters_interior
    {n : Nat} (f : (Fin n → Real) → EReal)
    (hf : ReasLib.IsJensenProperConvex f)
    {x u : Fin n → Real}
    (hx : x ∈ effectiveDomain (Set.univ : Set (Fin n → Real)) f)
    (hu : ∃ t : Real, 0 < t ∧
      x + t • u ∈ interior (effectiveDomain (Set.univ : Set (Fin n → Real)) f)) :
    subdifferentialSupportAt f x u = upperDirectionalDerivativeAt f x u := by
  let D := upperDirectionalDerivativeAt f x
  let S := (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x
  have hp := ReasLib.properConvexFunctionOn_univ_of_jensen f hf
  have hfinite : f x ≠ ⊤ ∧ f x ≠ ⊥ := ⟨mem_effectiveDomain_imp_ne_top hx, hf.1.1 x⟩
  have hspec := (directional_subdiff_spec f hp.1 x hfinite (0 : Module.Dual ℝ (Fin n → ℝ))).2
  obtain ⟨t, ht, htInt⟩ := hu
  have htRi : x + t • u ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ f) := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact interior_subset_intrinsicInterior htInt
  have htuRi : t • u ∈ euclideanRelativeInterior_fin n (effectiveDomain Set.univ D) := by
    simpa [D] using sub_mem_ri_directional_domain f hp.1 x (x + t • u) hfinite htRi
  have htuRiEuclidean :
      (EuclideanSpace.equiv (Fin n) ℝ).symm (t • u) ∈
        euclideanRelativeInterior n
          ((EuclideanSpace.equiv (Fin n) ℝ) ⁻¹' effectiveDomain Set.univ D) := by
    rw [← (EuclideanSpace.equiv (Fin n) ℝ).image_symm_eq_preimage (effectiveDomain Set.univ D)]
    exact (mem_euclideanRelativeInterior_fin_iff (n := n)).1 htuRi
  have hAtScale : subdifferentialSupportAt f x (t • u) = D (t • u) := by
    rw [← congrFun hspec.2.2 (t • u)]
    by_cases hsub : (subgradientInequalitySet f x).Nonempty
    · simpa using convexFunctionClosure_eq_on_ri
        (directional_proper_of_subdiff_nonempty f hp x hsub) _ htuRiEuclidean
    · simpa using convexFunctionClosure_agrees_on_ri_of_improper
        (directional_improper_of_subdiff_empty f hp.1 x hfinite hsub) _ htuRiEuclidean
  have hDpos := (convex_directionalDerivative_monotone_exists_and_sublinear f hp.1 x hfinite).2.1
  have hSuppScale : subdifferentialSupportAt f x (t • u) =
      (t : EReal) * subdifferentialSupportAt f x u := by
    by_cases hsub : (subgradientInequalitySet f x).Nonempty
    · have hne : S.Nonempty := (dotProductEquiv ℝ (Fin n)).surjective.nonempty_preimage.mpr hsub
      rw [← coordinateSupport_subdiff, ← coordinateSupport_subdiff]
      exact (SupportFunction.coordinate_closedProperConvex_posHom S hne hspec.2.1).2.2 u t ht
    · have hempty := Set.not_nonempty_iff_eq_empty.mp hsub
      simp [subdifferentialSupportAt, hempty, EReal.coe_mul_bot_of_pos ht]
  have hDScale : D (t • u) = (t : EReal) * D u := hDpos u t ht
  rw [hSuppScale, hDScale] at hAtScale
  simpa only [EReal.coe_inv_mul_coe_mul_cancel_of_pos ht] using
    congrArg (fun z : EReal ↦ ((t⁻¹ : ℝ) : EReal) * z) hAtScale

end ERealConvex
