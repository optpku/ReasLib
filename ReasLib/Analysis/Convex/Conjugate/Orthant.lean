/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.Indicator
public import ReasLib.Analysis.Convex.PolarCone.Coordinate
public import ReasLib.Analysis.Convex.InfimalConvolution
import ReasLib.Analysis.Convex.Conjugate.Sum
import ReasLib.Analysis.Convex.Conjugate.Envelope
import Mathlib.Tactic.FinCases

/-!
# Fenchel conjugacy and orthant restrictions

The polar of the nonnegative coordinate orthant is the nonpositive orthant,
and their extended indicators are related by Fenchel conjugation. Infimal
convolution with the nonpositive orthant indicator takes the infimum over
coordinatewise upper bounds. For a closed proper convex function, the
conjugate of its restriction to the nonnegative orthant is the convex closure
of this infimum applied to its conjugate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

open scoped Matrix BigOperators Pointwise

/-- The dot-product polar of the nonnegative orthant is the nonpositive orthant. -/
theorem PointedCone.negDotProduct_dual_nonnegOrthant {n : Nat} :
    (PointedCone.dual (-dotProductBilin ℝ ℝ) {x : Fin n → ℝ | 0 ≤ x} :
        Set (Fin n → ℝ)) =
      {xStar : Fin n → ℝ | xStar ≤ 0} := by
  classical
  ext xStar
  change xStar ∈ PointedCone.dual (-dotProductBilin ℝ ℝ) {x : Fin n → ℝ | 0 ≤ x} ↔
    xStar ≤ 0
  rw [PointedCone.mem_negDotProduct_dual_iff]
  constructor
  · intro hx i
    have hxmem : Pi.single i (1 : ℝ) ∈ {x : Fin n → ℝ | 0 ≤ x} := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp
      · simp [Pi.single, hji]
    have hdot : dotProduct (Pi.single i (1 : ℝ)) xStar ≤ 0 := hx _ hxmem
    simpa using hdot
  · intro hxStar x hx
    have hx' : 0 ≤ x := by simpa using hx
    have hsum : ∑ i : Fin n, x i * xStar i ≤ (0 : ℝ) := by
      classical
      refine Finset.sum_nonpos ?_
      intro i hi
      exact mul_nonpos_of_nonneg_of_nonpos (hx' i) (hxStar i)
    simpa [dotProduct] using hsum

/-- The Fenchel conjugate of the nonnegative-orthant indicator is the nonpositive-orthant indicator. -/
theorem ERealConvex.fenchelConjugate_indicator_nonnegOrthant {n : Nat} :
    ERealConvex.fenchelConjugate (extendedIndicator {x : Fin n → ℝ | 0 ≤ x}) =
      extendedIndicator {xStar : Fin n → ℝ | xStar ≤ 0} := by
  classical
  let K : ConvexCone ℝ (Fin n → ℝ) :=
    { carrier := {x : Fin n → ℝ | 0 ≤ x}
      smul_mem' := by
        intro c hc x hx
        have hx' : 0 ≤ x := by simpa using hx
        intro i
        have hx_i : 0 ≤ x i := hx' i
        have hc0 : 0 ≤ c := le_of_lt hc
        simpa [Pi.smul_apply, smul_eq_mul] using mul_nonneg hc0 hx_i
      add_mem' := by
        intro x hx y hy
        have hx' : 0 ≤ x := by simpa using hx
        have hy' : 0 ≤ y := by simpa using hy
        intro i
        have hx_i : 0 ≤ x i := hx' i
        have hy_i : 0 ≤ y i := hy' i
        simpa [Pi.add_apply] using add_nonneg hx_i hy_i }
  have hKne : (K : Set (Fin n → ℝ)).Nonempty := ⟨0, by change (0 : Fin n → ℝ) ≤ 0; exact le_rfl⟩
  rw [ERealConvex.fenchelConjugate_extendedIndicator_eq_coordinate]
  change SupportFunction.coordinate (K : Set (Fin n → ℝ)) = _
  rw [SupportFunction.coordinate_convexCone_eq_polarIndicator K hKne]
  exact congrArg extendedIndicator PointedCone.negDotProduct_dual_nonnegOrthant

/-- Infimal convolution with the nonpositive orthant indicator is an infimum over upper bounds. -/
theorem infimal_convolution_nonposOrthant_eq_sInf_Ici {n : Nat}
    (p : (Fin n → ℝ) → EReal) (hp : ∀ z, p z ≠ (⊥ : EReal)) :
    infimal_convolution p (extendedIndicator {u : Fin n → ℝ | u ≤ 0}) =
      fun xStar => sInf (p '' Set.Ici xStar) := by
  classical
  funext xStar
  have hparam :=
    infimal_convolution_eq_sInf_param (f := p)
      (g := extendedIndicator {u : Fin n → ℝ | u ≤ 0}) xStar
  set S1 : Set EReal :=
    { r : EReal |
      ∃ z : Fin n → ℝ, r = extendedIndicator {u : Fin n → ℝ | u ≤ 0} z + p (xStar - z) } with
    hS1
  set S2 : Set EReal := p '' Set.Ici xStar with hS2
  have h1 : sInf S1 ≤ sInf S2 := by
    refine le_sInf ?_
    intro r hr
    rcases hr with ⟨y, hy, rfl⟩
    have hz : xStar - y ≤ 0 := by
      intro i
      exact sub_nonpos.mpr (hy i)
    have hmem : p y ∈ S1 := by
      refine ⟨xStar - y, ?_⟩
      have hxy : xStar - (xStar - y) = y := by
        simp
      rw [extendedIndicator_of_mem (C := {u : Fin n → ℝ | u ≤ 0}) hz, zero_add, hxy]
    exact sInf_le hmem
  have h2 : sInf S2 ≤ sInf S1 := by
    refine le_sInf ?_
    intro r hr
    rcases hr with ⟨z, rfl⟩
    by_cases hz : z ≤ 0
    · have hx : xStar ≤ xStar - z := by
        intro i
        have hz_i : z i ≤ 0 := hz i
        have hnonneg : 0 ≤ -z i := by exact neg_nonneg.mpr hz_i
        have hle : xStar i ≤ xStar i + (-z i) := le_add_of_nonneg_right hnonneg
        simpa [sub_eq_add_neg] using hle
      have hmem : p (xStar - z) ∈ S2 := ⟨xStar - z, hx, rfl⟩
      have hle : sInf S2 ≤ p (xStar - z) := sInf_le hmem
      simpa only [extendedIndicator_of_mem (C := {u : Fin n → ℝ | u ≤ 0}) hz, zero_add] using hle
    · have htop : extendedIndicator {u : Fin n → ℝ | u ≤ 0} z + p (xStar - z) = (⊤ : EReal) := by
        rw [extendedIndicator_of_not_mem (C := {u : Fin n → ℝ | u ≤ 0}) hz, EReal.top_add_of_ne_bot (hp _)]
      simp [htop]
  have hEq : sInf S1 = sInf S2 := le_antisymm h1 h2
  calc
    infimal_convolution p (extendedIndicator {u : Fin n → ℝ | u ≤ 0}) xStar = sInf S1 := by
      simpa [hS1] using hparam
    _ = sInf S2 := hEq

/-- For a closed proper convex function on the whole coordinate space, the conjugate
of its restriction to the nonnegative orthant is the convex closure of the infimum
of its conjugate over coordinatewise upper bounds. -/
theorem ERealConvex.fenchelConjugate_restrict_nonnegOrthant {n : ℕ}
    (h : (Fin n → ℝ) → EReal) (hclosed : ERealFunction.ClosedConvexFunction h)
    (hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) h) :
    let f : (Fin n → ℝ) → EReal :=
      fun x => @ite EReal (0 ≤ x) (Classical.propDecidable _) (h x) ⊤
    let g : (Fin n → ℝ) → EReal :=
      fun xStar => sInf (ERealConvex.fenchelConjugate h '' Set.Ici xStar)
    ERealConvex.fenchelConjugate f = convexFunctionClosure g := by
  classical
  let Kset : Set (Fin n → ℝ) := {x : Fin n → ℝ | 0 ≤ x}
  let Nset : Set (Fin n → ℝ) := {x : Fin n → ℝ | x ≤ 0}
  let f' : (Fin n → ℝ) → EReal :=
    fun x => @ite EReal (0 ≤ x) (Classical.propDecidable _) (h x) ⊤
  let g' : (Fin n → ℝ) → EReal :=
    fun xStar => sInf (ERealConvex.fenchelConjugate h '' Set.Ici xStar)
  have hnotbot : ∀ x, h x ≠ (⊥ : EReal) := by
    intro x
    exact hproper.2.2 x (by simp)
  have hf_eq : f' = fun x => h x + extendedIndicator Kset x := by
    funext x
    have hvalue := congrFun (ite_mem_eq_add_extendedIndicator Kset h hnotbot) x
    change @ite EReal (0 ≤ x) (Classical.propDecidable _) (h x) ⊤ =
      h x + extendedIndicator Kset x
    by_cases hx : 0 ≤ x
    · have hm : x ∈ Kset := hx
      rw [ite_eq_left hx]
      simpa only [ite_eq_left hm, Pi.add_apply] using hvalue
    · have hm : x ∉ Kset := hx
      rw [ite_eq_right hx]
      simpa only [ite_eq_right hm, Pi.add_apply] using hvalue
  have hKconv : Convex ℝ Kset := by
    simpa [Kset, Set.Ici] using (convex_Ici (r := (0 : Fin n → ℝ)))
  have hKne : Kset.Nonempty := by
    refine ⟨0, ?_⟩
    simp [Kset]
  have hproper_indicator :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (extendedIndicator Kset) :=
    properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty (C := Kset) hKconv hKne
  have hclosure_h : convexFunctionClosure h = h :=
    convexFunctionClosure_eq_of_closedConvexFunction (f := h) hclosed hnotbot
  have hKclosed : IsClosed Kset := isClosed_Ici (a := (0 : Fin n → ℝ))
  have hclosed_indicator := ERealFunction.closedConvexFunction_extendedIndicator hKclosed hKconv
  have hnotbot_indicator : ∀ x, extendedIndicator Kset x ≠ (⊥ : EReal) := by
    intro x
    by_cases hx : x ∈ Kset
    · rw [extendedIndicator_of_mem hx]
      exact EReal.coe_ne_bot 0
    · rw [extendedIndicator_of_not_mem hx]
      exact top_ne_bot
  have hclosure_indicator :
      convexFunctionClosure (extendedIndicator Kset) = extendedIndicator Kset :=
    convexFunctionClosure_eq_of_closedConvexFunction
      (f := extendedIndicator Kset) hclosed_indicator hnotbot_indicator
  let F : Fin 2 → (Fin n → ℝ) → EReal := fun i => if i = 0 then h else extendedIndicator Kset
  have hproperF : ∀ i, ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (F i) := by
    intro i
    fin_cases i
    · simpa [F] using hproper
    · simpa [F] using hproper_indicator
  have hfenchel :=
    ERealConvex.conjugate_sum_closures_eq_closure_infConv
      F hproperF
  have hInf :
      infimalConvolutionFamily (fun i => ERealConvex.fenchelConjugate (F i)) =
        infimal_convolution (ERealConvex.fenchelConjugate h)
          (ERealConvex.fenchelConjugate (extendedIndicator Kset)) := by
    have hF : (fun i => ERealConvex.fenchelConjugate (F i)) =
        (fun i : Fin 2 => if i = 0 then ERealConvex.fenchelConjugate h
          else ERealConvex.fenchelConjugate (extendedIndicator Kset)) := by
      funext i
      by_cases hi : i = 0 <;> simp only [F, hi, ite_true, ite_false]
    rw [hF]
    exact (infimal_convolution_eq_family_two
      (ERealConvex.fenchelConjugate h) (ERealConvex.fenchelConjugate (extendedIndicator Kset))).symm
  have hfenchel' :
      ERealConvex.fenchelConjugate (fun x => h x + extendedIndicator Kset x) =
        convexFunctionClosure
          (infimal_convolution (ERealConvex.fenchelConjugate h)
            (ERealConvex.fenchelConjugate (extendedIndicator Kset))) := by
    simpa [F, Fin.sum_univ_two, hclosure_h, hclosure_indicator, hInf] using hfenchel
  have hindicator :
      ERealConvex.fenchelConjugate (extendedIndicator Kset) = extendedIndicator Nset := by
    simpa [Kset, Nset] using
      (ERealConvex.fenchelConjugate_indicator_nonnegOrthant (n := n))
  have hproperStar :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (ERealConvex.fenchelConjugate h) :=
    proper_fenchelConjugate_of_proper n (f := h) hproper
  have hstar_notbot : ∀ z, ERealConvex.fenchelConjugate h z ≠ (⊥ : EReal) := by
    intro z
    exact hproperStar.2.2 z (by simp)
  have hinf :
      infimal_convolution (ERealConvex.fenchelConjugate h) (extendedIndicator Nset) =
        fun xStar => sInf (ERealConvex.fenchelConjugate h '' Set.Ici xStar) := by
    simpa [Nset] using
      (infimal_convolution_nonposOrthant_eq_sInf_Ici
        (p := ERealConvex.fenchelConjugate h) hstar_notbot)
  have hfinal : ERealConvex.fenchelConjugate f' = convexFunctionClosure g' := by
    calc
      ERealConvex.fenchelConjugate f' =
          ERealConvex.fenchelConjugate (fun x => h x + extendedIndicator Kset x) := by
            simp [hf_eq]
      _ =
          convexFunctionClosure
            (infimal_convolution (ERealConvex.fenchelConjugate h)
              (ERealConvex.fenchelConjugate (extendedIndicator Kset))) := hfenchel'
      _ =
          convexFunctionClosure
            (infimal_convolution (ERealConvex.fenchelConjugate h) (extendedIndicator Nset)) := by
            simp [hindicator]
      _ = convexFunctionClosure g' := by
            simp [g', hinf]
  exact hfinal
