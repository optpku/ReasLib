/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.DirectionalDerivative.EReal
public import ReasLib.Analysis.Convex.Subdifferential.DirectionalDerivative
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.SupportFunction.Coordinate
import ReasLib.Analysis.Convex.Conjugate.Envelope
import ReasLib.Analysis.Convex.Conjugate.Homogeneity
import ReasLib.Analysis.Convex.FunctionClosure.RelativeInterior
import ReasLib.Analysis.Convex.ImproperFunction
import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.NormNum

/-!
# Directional derivatives and subdifferential support

At a finite point of an extended-real convex function on a Euclidean coordinate
space, supporting slopes are the linear minorants of the right directional
derivative. They form a closed convex set whose support function is the
convex-function closure of that derivative.

An empty subdifferential forces the directional derivative to be negative infinity
toward the relative interior of the effective domain and positive infinity in
the opposite direction. For a proper convex function with a nonempty bounded
subdifferential, all right directional derivatives at that point are finite.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 23.
-/

open scoped Pointwise

public section

namespace ERealConvex

/-- A supporting slope bounds every positive directional difference quotient from below. -/
lemma subgradient_le_directionalQuotient {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → EReal) (x : E)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (xStar : Module.Dual ℝ (E))
    (hg : SatisfiesSubgradientInequality f x xStar)
    (y : E) {t : ℝ} (ht : 0 < t) :
    ((xStar y : ℝ) : EReal) ≤ directionalDifferenceQuotientAt f x y t := by
  let z : E := x + t • y
  have hnumerator :
      ((xStar (t • y) : ℝ) : EReal) ≤ f z - f x := by
    exact
      (EReal.le_sub_iff_add_le (a := ((xStar (t • y) : ℝ) : EReal)) (b := f x) (c := f z)
        (Or.inl hx.2) (Or.inl hx.1)).2
        (by
          simpa [z, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hg z)
  have ht_nonneg_ereal : (0 : EReal) ≤ (t : EReal) := by
    exact_mod_cast le_of_lt ht
  have ht_ne_zero_ereal : (t : EReal) ≠ 0 := by
    exact_mod_cast ht.ne'
  have hdiv :=
    (EReal.monotone_div_right_of_nonneg (b := (t : EReal)) ht_nonneg_ereal) hnumerator
  have hscale :
      (((xStar (t • y) : ℝ) : EReal) / (t : EReal)) = ((xStar y : ℝ) : EReal) := by
    have hdiv_eq :=
      (EReal.div_eq_iff (a := ((xStar y : ℝ) : EReal)) (b := (t : EReal))
        (c := ((xStar (t • y) : ℝ) : EReal)) (by simp) (by simp) ht_ne_zero_ereal)
    refine hdiv_eq.2 ?_
    simp [mul_comm]
  calc
    ((xStar y : ℝ) : EReal) =
        (((xStar (t • y) : ℝ) : EReal) / (t : EReal)) := hscale.symm
    _ ≤ directionalDifferenceQuotientAt f x y t := by
      simpa [directionalDifferenceQuotientAt, z] using hdiv

/-- At a finite point of a convex function, the supporting slopes are exactly the linear
minorants of the right directional derivative. -/
lemma subgradient_iff_le_directional {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (xStar : Module.Dual ℝ (Fin n → ℝ)) :
    SatisfiesSubgradientInequality f x xStar ↔
      ∀ y : Fin n → ℝ, ((xStar y : ℝ) : EReal) ≤ upperDirectionalDerivativeAt f x y := by
  rcases convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx with
    ⟨hdir, _hpos, _hconv, _hzero, _hsymm⟩
  constructor
  · intro hg y
    rcases hdir y with ⟨_hmono, _htend, hsInfEq⟩
    rw [hsInfEq]
    have hone_pos : 0 < (1 : ℝ) := by norm_num
    have hquot_nonempty :
        ((Set.Ioi (0 : ℝ)).image fun t : ℝ ↦ directionalDifferenceQuotientAt f x y t).Nonempty := by
      refine ⟨directionalDifferenceQuotientAt f x y 1, ?_⟩
      exact ⟨1, hone_pos, rfl⟩
    refine le_csInf hquot_nonempty ?_
    intro q hq
    rcases hq with ⟨t, ht, rfl⟩
    exact
      subgradient_le_directionalQuotient
        f x hx xStar hg y ht
  · intro hminor z
    let y : Fin n → ℝ := z - x
    rcases hdir y with ⟨_hmono, _htend, hsInfEq⟩
    have hy_le :
        ((xStar y : ℝ) : EReal) ≤ upperDirectionalDerivativeAt f x y := hminor y
    have hquot_bdd :
        BddBelow ((Set.Ioi (0 : ℝ)).image fun t : ℝ ↦ directionalDifferenceQuotientAt f x y t) := by
      refine ⟨⊥, ?_⟩
      intro q hq
      simp
    have hone_pos : 0 < (1 : ℝ) := by norm_num
    have hy_le_quot :
        ((xStar y : ℝ) : EReal) ≤ directionalDifferenceQuotientAt f x y 1 := by
      rw [hsInfEq] at hy_le
      have hsInf_le :
          sInf ((Set.Ioi (0 : ℝ)).image fun t : ℝ ↦ directionalDifferenceQuotientAt f x y t) ≤
            directionalDifferenceQuotientAt f x y 1 := by
        exact csInf_le hquot_bdd ⟨1, hone_pos, rfl⟩
      exact le_trans hy_le hsInf_le
    have hstep :
        ((xStar (z - x) : ℝ) : EReal) ≤ f z - f x := by
      simpa [directionalDifferenceQuotientAt, y, one_smul, sub_eq_add_neg, add_assoc,
        add_left_comm, add_comm] using hy_le_quot
    have hadd :
        ((xStar (z - x) : ℝ) : EReal) + f x ≤ f z :=
      (EReal.le_sub_iff_add_le (a := ((xStar (z - x) : ℝ) : EReal)) (b := f x) (c := f z)
        (Or.inl hx.2) (Or.inl hx.1)).1 hstep
    simpa [add_comm, add_left_comm, add_assoc] using hadd

/-- In coordinates, a supporting slope is characterized by the dot product bounds
on the right directional derivative. -/
lemma mem_coordinateSubdiff_iff {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (v : Fin n → ℝ) :
    dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet f x ↔
      ∀ y : Fin n → ℝ, ((dotProduct y v : ℝ) : EReal) ≤ upperDirectionalDerivativeAt f x y := by
  simpa [dotProduct_comm, mem_subgradientInequalitySet] using
    (subgradient_iff_le_directional
      f hf x hx (dotProductEquiv ℝ (Fin n) v))

/-- The coordinate support of the supporting slopes equals their dual evaluation support. -/
theorem coordinateSupport_subdiff {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x y : Fin n → ℝ) :
    SupportFunction.coordinate ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) y =
      subdifferentialSupportAt f x y := by
  rw [SupportFunction.coordinate_apply, subdifferentialSupportAt_eq_sSup]
  congr 1
  ext z
  constructor
  · rintro ⟨v, hv, hz⟩
    exact ⟨dotProductEquiv ℝ (Fin n) v, hv, by simpa [dotProduct_comm] using hz⟩
  · rintro ⟨g, hg, hz⟩
    let v := (dotProductEquiv ℝ (Fin n)).symm g
    have hv : dotProductEquiv ℝ (Fin n) v = g := LinearEquiv.apply_symm_apply _ _
    refine ⟨v, ?_, ?_⟩
    · change dotProductEquiv ℝ (Fin n) v ∈ subgradientInequalitySet f x
      rwa [hv]
    · rw [← hz, ← hv]
      simp [dotProduct_comm]

/-- The support of the supporting slopes can also be computed as a supremum of
coordinate pairings. -/
theorem sSup_pairing_subdiff {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (x y : Fin n → ℝ) :
    sSup {a : EReal | ∃ v ∈ (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x,
      a = ((dotProduct v y : ℝ) : EReal)} = subdifferentialSupportAt f x y := by
  rw [← coordinateSupport_subdiff, SupportFunction.coordinate_apply]
  congr 1
  ext a
  exact ⟨fun ⟨v, hv, ha⟩ ↦ ⟨v, hv, ha.symm⟩, fun ⟨v, hv, ha⟩ ↦ ⟨v, hv, ha.symm⟩⟩

/-- At a finite point of a convex function, the coordinate set of supporting slopes is closed
and convex. Its support is the convex-function closure of the right directional derivative. -/
theorem directional_subdiff_closure {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    IsClosed ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ∧
    Convex ℝ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ∧
    convexFunctionClosure (upperDirectionalDerivativeAt f x) = subdifferentialSupportAt f x := by
  let D := upperDirectionalDerivativeAt f x
  rcases convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx with
    ⟨_, hpos, hconv, hzero, _⟩
  have hnotTop : ¬ ∀ y, D y = (⊤ : EReal) := fun h ↦ by
    have := h 0
    change upperDirectionalDerivativeAt f x 0 = ⊤ at this
    rw [hzero] at this
    exact (by simp : (0 : EReal) ≠ ⊤) this
  obtain ⟨C, hclosed, hconvex, hsupport, hC⟩ :=
    clConv_eq_coordinate_support_of_posHom D hpos hconv hnotTop
  have hset : (dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x = C := by
    rw [hC]
    ext v
    exact mem_coordinateSubdiff_iff f hf x hx v
  refine ⟨hset.symm ▸ hclosed, hset.symm ▸ hconvex, ?_⟩
  calc
    convexFunctionClosure D = fenchelConjugate (fenchelConjugate D) :=
      (biconjugate_eq_convexFunctionClosure hconv).symm
    _ = clConv n D := fenchelConjugate_biconjugate_eq_clConv n D
    _ = SupportFunction.coordinate C := hsupport
    _ = subdifferentialSupportAt f x := by
      rw [← hset]
      funext y
      exact coordinateSupport_subdiff f x y

/-- The linear minorant characterization, closedness, convexity, and support formula
for the supporting slopes at a finite point of a convex function. -/
theorem directional_subdiff_spec {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (xStar : Module.Dual ℝ (Fin n → ℝ)) :
    (SatisfiesSubgradientInequality f x xStar ↔
      ∀ y : Fin n → ℝ, ((xStar y : ℝ) : EReal) ≤ upperDirectionalDerivativeAt f x y) ∧
    IsClosed ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ∧
    Convex ℝ ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x) ∧
    convexFunctionClosure (upperDirectionalDerivativeAt f x) = subdifferentialSupportAt f x :=
  ⟨subgradient_iff_le_directional f hf x hx xStar, directional_subdiff_closure f hf x hx⟩

/-- A convex function with a supporting slope at a finite point is proper. -/
lemma proper_of_mem_subdiff {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (g : Module.Dual ℝ (Fin n → ℝ)) (hg : g ∈ subgradientInequalitySet f x) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
  have hconvOn : ConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f := by
    simpa [ConvexFunction] using hf
  have hxdom : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f := by
    refine ⟨(f x).toReal, ?_⟩
    exact epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ))) (x := x) (μ := (f x).toReal)
      (by simp) (by rw [EReal.coe_toReal hx.1 hx.2])
  refine (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
    (S := (Set.univ : Set (Fin n → ℝ))) (f := f)).2 ?_
  refine ⟨hconvOn, ⟨x, hxdom⟩, ?_⟩
  intro z hz
  have hbotz : f z ≠ (⊥ : EReal) := by
    intro hzbot
    have hineq : f z ≥ f x + ((g (z - x) : ℝ) : EReal) := hg z
    have hEqBot : f x + ((g (z - x) : ℝ) : EReal) = (⊥ : EReal) := by
      exact le_antisymm (by simpa [hzbot] using hineq) bot_le
    have hrealBot : (((g z - g x : ℝ)) : EReal) = (⊥ : EReal) := by
      simpa [hx.1, hx.2] using hEqBot
    exact EReal.coe_ne_bot _ hrealBot
  exact ⟨hbotz, mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hz⟩

/-- At a finite point without any supporting slope, the right directional derivative
of a convex function is improper. -/
lemma directional_improper_of_subdiff_empty {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (hEmpty : ¬ Set.Nonempty (subgradientInequalitySet f x)) :
    ImproperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (upperDirectionalDerivativeAt f x) := by
  let D : (Fin n → ℝ) → EReal := upperDirectionalDerivativeAt f x
  rcases convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx with
    ⟨_hdir, _hpos, hconvD, _hzero, _hsymm⟩
  have hsubEmpty : subgradientInequalitySet f x = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
  have hclosureEq :
      convexFunctionClosure D = subdifferentialSupportAt f x := by
    simpa [D] using
      (directional_subdiff_closure f hf x hx).2.2
  have hclosureBot : convexFunctionClosure D = fun _ ↦ (⊥ : EReal) := by
    funext y
    have hy :
        convexFunctionClosure D y = (⊥ : EReal) := by
      rw [hclosureEq, subdifferentialSupportAt_eq_sSup]
      simp [hsubEmpty]
    simpa using hy
  have hnotProper : ¬ ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) D := by
    intro hproperD
    have hproperClosure :
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (convexFunctionClosure D) :=
      (convexFunctionClosure_closed_properConvexFunctionOn_and_agrees_on_ri
        (f := D) hproperD).1.2
    have hneBot0 : convexFunctionClosure D 0 ≠ (⊥ : EReal) := hproperClosure.2.2 0 (by simp)
    exact hneBot0 (by simpa [hclosureBot])
  refine ⟨?_, hnotProper⟩
  simpa [ConvexFunction] using hconvD

/-- The opposite direction is infinite above when the direction is infinite below
and the symmetry inequality holds. -/
private lemma opposite_directional_top_of_bot {n : ℕ}
    (D : (Fin n → ℝ) → EReal)
    (hsymm : ∀ y : Fin n → ℝ, -(D (-y)) ≤ D y)
    (y : Fin n → ℝ) (hybot : D y = (⊥ : EReal)) :
    D (-y) = (⊤ : EReal) := by
  by_cases htop : D (-y) = (⊤ : EReal)
  · exact htop
  by_cases hbot : D (-y) = (⊥ : EReal)
  · have : (⊤ : EReal) ≤ (⊥ : EReal) := by
      simpa [hybot, hbot] using hsymm y
    exact (bot_lt_top.not_ge this).elim
  have hfinite :
      - (D (-y)) = (((-(D (-y)).toReal : ℝ)) : EReal) := by
    rw [← EReal.coe_toReal htop hbot]
    simp
  have : (((-(D (-y)).toReal : ℝ)) : EReal) ≤ (⊥ : EReal) := by
    simpa [hybot, hfinite] using hsymm y
  exact (EReal.bot_lt_coe (-(D (-y)).toReal)).not_ge this |> False.elim

/-- A direction from a finite point to the relative interior of the effective domain
lies in the relative interior of the directional derivative domain. -/
lemma sub_mem_ri_directional_domain {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x z : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal))
    (hzri : z ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) :
    z - x ∈ euclideanRelativeInterior_fin n
      (effectiveDomain (Set.univ : Set (Fin n → ℝ)) (upperDirectionalDerivativeAt f x)) := by
  let D : (Fin n → ℝ) → EReal := upperDirectionalDerivativeAt f x
  let domf : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
  let domD : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) D
  let A : Set (Fin n → ℝ) := domf + ({-x} : Set (Fin n → ℝ))
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  rcases convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx with
    ⟨hdir, _hpos, _hconvD, _hzero, _hsymm⟩
  have hdomfConv : Convex ℝ domf :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hf
  have hAri :
      z - x ∈ euclideanRelativeInterior_fin n A := by
    change z - x ∈ euclideanRelativeInterior_fin n (domf + ({-x} : Set (Fin n → ℝ)))
    rw [euclideanRelativeInterior_fin_add_eq_and_closure_add_superset hdomfConv
      (by simpa using convex_singleton (-x))]
    refine ⟨z, hzri, -x, ?_, ?_⟩
    · simpa [euclideanRelativeInterior_fin_singleton]
    · simp [sub_eq_add_neg]
  have hAsub : A ⊆ domD := by
    intro y hy
    rcases hy with ⟨u, hu, v, hv, rfl⟩
    have hvx : v = -x := by simpa using hv
    subst hvx
    have hy_lt_top : D (u - x) < (⊤ : EReal) := by
      have hDu_le :
          D (u - x) ≤ directionalDifferenceQuotientAt f x (u - x) 1 := by
        rcases hdir (u - x) with ⟨_hmono, _htend, hsInfEq⟩
        have hQ_bdd :
            BddBelow ((Set.Ioi (0 : ℝ)).image fun t : ℝ ↦
              directionalDifferenceQuotientAt f x (u - x) t) := by
          refine ⟨⊥, ?_⟩
          intro q hq
          simp
        have hle' :
            upperDirectionalDerivativeAt f x (u - x) ≤
              directionalDifferenceQuotientAt f x (u - x) 1 := by
          rw [hsInfEq]
          exact csInf_le hQ_bdd ⟨1, by simpa, rfl⟩
        simpa [D] using hle'
      have hquot_lt_top :
          directionalDifferenceQuotientAt f x (u - x) 1 < (⊤ : EReal) := by
        by_cases huBot : f u = (⊥ : EReal)
        · simpa [directionalDifferenceQuotientAt, huBot, one_smul, sub_eq_add_neg, add_assoc,
            add_left_comm, add_comm, hx.1, hx.2]
        · have huTop : f u ≠ (⊤ : EReal) :=
            mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hu
          have : directionalDifferenceQuotientAt f x (u - x) 1 =
              f u - f x := by
            simp [directionalDifferenceQuotientAt, one_smul, sub_eq_add_neg, add_assoc,
              add_left_comm, add_comm]
          rw [this]
          exact lt_of_le_of_ne le_top
            (by
              rw [sub_eq_add_neg]
              exact EReal.add_ne_top huTop (by simpa using hx.2))
      exact lt_of_le_of_lt hDu_le hquot_lt_top
    refine ⟨(D (u - x)).toReal, ?_⟩
    exact epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ))) (x := u - x)
      (μ := (D (u - x)).toReal) (by simp) (by
        by_cases hbot : D (u - x) = (⊥ : EReal)
        · simp [hbot]
        · have htop : D (u - x) ≠ (⊤ : EReal) := ne_of_lt hy_lt_top
          rw [EReal.coe_toReal htop hbot])
  have hzero_mem_A : (0 : Fin n → ℝ) ∈ A := by
    refine ⟨x, ?_, -x, by simp, ?_⟩
    · refine ⟨(f x).toReal, ?_⟩
      exact epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ))) (x := x)
        (μ := (f x).toReal) (by simp) (by rw [EReal.coe_toReal hx.1 hx.2])
    · simp
  have haff : affineSpan ℝ A = affineSpan ℝ domD := by
    apply le_antisymm
    · exact affineSpan_mono ℝ hAsub
    · refine affineSpan_le.2 ?_
      intro y hy
      have hy_lt : D y < (⊤ : EReal) := by
        simpa [domD, effectiveDomain_eq] using hy
      rcases hdir y with ⟨_hmono, _htend, hsInfEq⟩
      let Q : Set EReal := (Set.Ioi (0 : ℝ)).image fun t : ℝ ↦
        directionalDifferenceQuotientAt f x y t
      have hQ_nonempty : Q.Nonempty := by
        refine ⟨directionalDifferenceQuotientAt f x y 1, ⟨1, by simpa, rfl⟩⟩
      have hsInf_lt_top : sInf Q < (⊤ : EReal) := by
        rw [← hsInfEq]
        exact hy_lt
      rcases exists_lt_of_csInf_lt hQ_nonempty hsInf_lt_top with ⟨q, hqQ, hq_lt_top⟩
      rcases hqQ with ⟨t, ht, rfl⟩
      have hxty_dom : x + t • y ∈ domf := by
        by_cases htop : f (x + t • y) = (⊤ : EReal)
        · have : directionalDifferenceQuotientAt f x y t = (⊤ : EReal) := by
            rw [directionalDifferenceQuotientAt, htop]
            simp [hx.1]
            exact EReal.top_div_of_pos_ne_top (by exact_mod_cast ht) (by simp)
          exact (this.not_lt hq_lt_top).elim
        · refine ⟨(f (x + t • y)).toReal, ?_⟩
          exact epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ))) (x := x + t • y)
            (μ := (f (x + t • y)).toReal) (by simp) (by
              by_cases hbot : f (x + t • y) = (⊥ : EReal)
              · simp [hbot]
              · rw [EReal.coe_toReal htop hbot])
      have hty_mem_A : t • y ∈ A := by
        refine ⟨x + t • y, hxty_dom, -x, by simp, ?_⟩
        simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      have hty_vec : t • y ∈ AffineSubspace.direction (affineSpan ℝ A) := by
        rw [direction_affineSpan]
        simpa using vsub_mem_vectorSpan ℝ hty_mem_A hzero_mem_A
      have hy_vec : y ∈ AffineSubspace.direction (affineSpan ℝ A) := by
        rw [direction_affineSpan] at hty_vec ⊢
        have ht0 : t ≠ 0 := by
          exact (show 0 < t by simpa using ht).ne'
        have : y = (t⁻¹ : ℝ) • (t • y) := by
          simp [smul_smul, ht0]
        rw [this]
        exact (vectorSpan ℝ A).smul_mem (t⁻¹) hty_vec
      have hzero_aff : (0 : Fin n → ℝ) ∈ affineSpan ℝ A := mem_affineSpan ℝ hzero_mem_A
      simpa using
        (AffineSubspace.vadd_mem_of_mem_direction hy_vec hzero_aff :
          y +ᵥ (0 : Fin n → ℝ) ∈ affineSpan ℝ A)
  have hAsub' : e.symm '' A ⊆ e.symm '' domD := by
    intro u hu
    rcases hu with ⟨v, hv, rfl⟩
    exact ⟨v, hAsub hv, rfl⟩
  have haff' : affineSpan ℝ (e.symm '' A) = affineSpan ℝ (e.symm '' domD) := by
    calc
      affineSpan ℝ (e.symm '' A) = (affineSpan ℝ A).map e.symm.toAffineMap := by
        symm
        simpa using (AffineSubspace.map_span (k := ℝ) (f := e.symm.toAffineMap) (s := A))
      _ = (affineSpan ℝ domD).map e.symm.toAffineMap := by rw [haff]
      _ = affineSpan ℝ (e.symm '' domD) := by
        simpa using (AffineSubspace.map_span (k := ℝ) (f := e.symm.toAffineMap) (s := domD))
  have hAri' :
      e.symm (z - x) ∈ euclideanRelativeInterior n (e.symm '' A) :=
    (mem_euclideanRelativeInterior_fin_iff (n := n) (C := A) (x := z - x)).1 hAri
  have hDomDri' :
      e.symm (z - x) ∈ euclideanRelativeInterior n (e.symm '' domD) :=
    (euclideanRelativeInterior_mono_of_subset_of_affineSpan_eq hAsub' haff') hAri'
  exact
    (mem_euclideanRelativeInterior_fin_iff (n := n) (C := domD) (x := z - x)).2 hDomDri'

/-- At a finite point, a supporting slope implies properness. With no supporting slope,
the right directional derivative is minus infinity along some direction and plus infinity
along its opposite. This holds along every direction from the point into the relative
interior of the effective domain. -/
theorem subdiff_or_directional_infinite {n : ℕ}
    (f : (Fin n → ℝ) → EReal) (hf : ConvexFunction f) (x : Fin n → ℝ)
    (hx : f x ≠ (⊤ : EReal) ∧ f x ≠ (⊥ : EReal)) :
    (Set.Nonempty (subgradientInequalitySet f x) →
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) ∧
    (¬ Set.Nonempty (subgradientInequalitySet f x) →
      (∃ y : Fin n → ℝ,
        upperDirectionalDerivativeAt f x y = (⊥ : EReal) ∧
          upperDirectionalDerivativeAt f x (-y) = (⊤ : EReal)) ∧
      ∀ z : Fin n → ℝ,
        z ∈ euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) →
          upperDirectionalDerivativeAt f x (z - x) = (⊥ : EReal) ∧
            upperDirectionalDerivativeAt f x (x - z) = (⊤ : EReal)) := by
  let D : (Fin n → ℝ) → EReal := upperDirectionalDerivativeAt f x
  rcases convex_directionalDerivative_monotone_exists_and_sublinear f hf x hx with
    ⟨_hdir, _hpos, _hconvD, _hzero, hsymmD⟩
  refine ⟨?_, ?_⟩
  · intro hsub
    rcases hsub with ⟨g, hg⟩
    exact proper_of_mem_subdiff f hf x hx g hg
  · intro hEmpty
    have himproperD :
        ImproperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) D :=
      directional_improper_of_subdiff_empty f hf x hx hEmpty
    have hpreimage_domD :
        ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) =
          ((fun a : Fin n → ℝ => (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm a) ''
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) := by
      ext u
      constructor
      · intro hu
        exact ⟨(u : Fin n → ℝ), hu, by simp⟩
      · rintro ⟨v, hv, rfl⟩
        simpa using hv
    have hdomfConv :
        Convex ℝ (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f) :=
      effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hf
    have hxdom : x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ)) f := by
      refine ⟨(f x).toReal, ?_⟩
      exact epigraph_mem_of_le_aux (S := (Set.univ : Set (Fin n → ℝ))) (x := x)
        (μ := (f x).toReal) (by simp) (by rw [EReal.coe_toReal hx.1 hx.2])
    have hri : (euclideanRelativeInterior_fin n (effectiveDomain Set.univ f)).Nonempty := by
      rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
      exact (intrinsicInterior_nonempty hdomfConv).2 ⟨x, hxdom⟩
    obtain ⟨z0, hz0ri⟩ := hri
    have hz0riD :
        z0 - x ∈ euclideanRelativeInterior_fin n
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) :=
      sub_mem_ri_directional_domain
        f hf x z0 hx hz0ri
    have hz0bot :
        D (z0 - x) = (⊥ : EReal) := by
      have hz0riD' :
          (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm (z0 - x) ∈
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) := by
        rw [hpreimage_domD]
        simpa using
          ((mem_euclideanRelativeInterior_fin_iff (n := n)
            (C := effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) (x := z0 - x)).1 hz0riD)
      simpa [D] using
        improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain
          (f := D) himproperD ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm (z0 - x))
          hz0riD'
    have hz0top :
        D (-(z0 - x)) = (⊤ : EReal) :=
      opposite_directional_top_of_bot D hsymmD (z0 - x) hz0bot
    refine ⟨⟨z0 - x, hz0bot, ?_⟩, ?_⟩
    · simpa [D, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hz0top
    · intro z hzri
      have hzriD :
          z - x ∈ euclideanRelativeInterior_fin n
            (effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) :=
        sub_mem_ri_directional_domain
          f hf x z hx hzri
      have hzbot :
          D (z - x) = (⊥ : EReal) := by
        have hzriD' :
            (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm (z - x) ∈
              euclideanRelativeInterior n
                ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
                  effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) := by
          rw [hpreimage_domD]
          simpa using
            ((mem_euclideanRelativeInterior_fin_iff (n := n)
              (C := effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) (x := z - x)).1 hzriD)
        simpa [D] using
          improperConvexFunctionOn_eq_bot_on_ri_effectiveDomain
            (f := D) himproperD ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm (z - x))
            hzriD'
      have hztop :
          D (-(z - x)) = (⊤ : EReal) :=
        opposite_directional_top_of_bot D hsymmD (z - x) hzbot
      refine ⟨hzbot, ?_⟩
      simpa [D, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hztop


/-- The upper directional derivative of a proper convex function is proper convex
at any point with a supporting slope. -/
lemma directional_proper_of_subdiff_nonempty
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn Set.univ f) (x : Fin n → ℝ)
    (hsub : Set.Nonempty (subgradientInequalitySet f x)) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (upperDirectionalDerivativeAt f x) := by
  let D : (Fin n → ℝ) → EReal := upperDirectionalDerivativeAt f x
  have hf : ConvexFunction f := by
    simpa [ConvexFunction] using hproper.1
  have hxFinite := finiteAt_of_subdiff_nonempty f hproper x hsub
  rcases convex_directionalDerivative_monotone_exists_and_sublinear f hf x hxFinite with
    ⟨_hdirData, _hpos, hconvD, hzero, _hsymm⟩
  rcases hsub with ⟨g, hg⟩
  refine (properConvexFunctionOn_iff_effectiveDomain_nonempty_finite
    (S := (Set.univ : Set (Fin n → ℝ))) (f := D)).2 ?_
  refine ⟨?_, ?_, ?_⟩
  · simpa [ConvexFunction, D] using hconvD
  · refine ⟨0, ⟨0, ?_⟩⟩
    refine ⟨Set.mem_univ 0, ?_⟩
    simp [D, hzero]
  · intro y hy
    constructor
    · have hminor : ((g y : ℝ) : EReal) ≤ D y :=
        le_upperDirectionalDerivative_of_mem_subdifferential f hproper g hg y
      intro hybot
      exact (EReal.bot_lt_coe (g y)).not_ge (hybot ▸ hminor)
    · exact mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := D) hy

/-- If the supporting slopes of a proper convex function are nonempty and bounded
in dot-product coordinates, every upper directional derivative is finite from above. -/
lemma directional_ne_top_of_bounded_subdiff
    {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hproper : ProperConvexFunctionOn Set.univ f) (x : Fin n → ℝ)
    (hsub : Set.Nonempty (subgradientInequalitySet f x))
    (hCbd : Bornology.IsBounded ((dotProductEquiv ℝ (Fin n)) ⁻¹' subgradientInequalitySet f x)) :
    ∀ y : Fin n → ℝ, upperDirectionalDerivativeAt f x y ≠ (⊤ : EReal) := by
  let D := upperDirectionalDerivativeAt f x
  have hxFinite := finiteAt_of_subdiff_nonempty f hproper x hsub
  have hDproper : ProperConvexFunctionOn Set.univ D :=
    directional_proper_of_subdiff_nonempty f hproper x hsub
  have hclosureEq : convexFunctionClosure D = subdifferentialSupportAt f x :=
    (directional_subdiff_closure f hproper.1 x hxFinite).2.2
  have hclosureTop (y : Fin n → ℝ) : convexFunctionClosure D y ≠ ⊤ := by
    rw [hclosureEq, ← coordinateSupport_subdiff]
    exact SupportFunction.coordinate_ne_top_of_isBounded hCbd y
  have hdomcl_univ :
      ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) (convexFunctionClosure D)) =
        (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
    ext z
    constructor
    · intro _hz
      simp
    · intro _hz
      have hzTop : convexFunctionClosure D (z : Fin n → ℝ) ≠ (⊤ : EReal) :=
        hclosureTop (z : Fin n → ℝ)
      simpa [effectiveDomain_eq] using (lt_top_iff_ne_top.mpr hzTop)
  have hriEq :
      euclideanRelativeInterior n
        ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (convexFunctionClosure D)) =
      euclideanRelativeInterior n
        ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) := by
    simpa [D] using
      (_root_.convexFunctionClosure_domain_spec
        (f := D) hDproper).2.2.2.1
  have hriDomD_univ :
      euclideanRelativeInterior n
        ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) =
        (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
    calc
      euclideanRelativeInterior n
          ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) =
        euclideanRelativeInterior n
          ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) (convexFunctionClosure D)) := by
              symm
              exact hriEq
      _ = euclideanRelativeInterior n (Set.univ : Set (EuclideanSpace ℝ (Fin n))) := by
            rw [hdomcl_univ]
      _ = Set.univ := by
            rw [euclideanRelativeInterior_eq_interior_of_affineSpan_eq_univ
              (n := n) (C := (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) (by simp)]
            simp
  have hriSub :
      euclideanRelativeInterior n
        ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) ⊆
      ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) :=
    (euclideanRelativeInterior_subset_closure n
      ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
        effectiveDomain (Set.univ : Set (Fin n → ℝ)) D)).1
  intro y
  have hyRi :
      (EuclideanSpace.equiv (Fin n) ℝ).symm y ∈
        euclideanRelativeInterior n
          ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
            effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) := by
    simpa [hriDomD_univ]
  have hyDom :
      (EuclideanSpace.equiv (Fin n) ℝ).symm y ∈
        ((fun z : EuclideanSpace ℝ (Fin n) => (z : Fin n → ℝ)) ⁻¹'
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) D) := hriSub hyRi
  exact mem_effectiveDomain_imp_ne_top (S := (Set.univ : Set (Fin n → ℝ))) (f := D) hyDom

end ERealConvex
