module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Instances.EReal.Lemmas

@[expose] public section

universe u

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The primal conjugate is the pointwise supremum of its affine defects. -/
public theorem primalConjugate_eq_iSup (f : E → EReal) :
    conjugate_function_primal f = fun y ↦ ⨆ x : E, ((((toDualMap ℝ E x) y : ℝ) : EReal) - f x) := by
  funext y
  rw [conjugate_function_primal_apply, conjugate_function_apply, sSup_range]
  simp [InnerProductSpace.toDualMap_apply_apply, real_inner_comm]

private lemma isConvexFunction_erealConst (c : EReal) :
    is_convex_function (fun _ : E ↦ c) := by
  by_cases hbot : c = ⊥
  · rw [hbot, is_convex_function_iff_convex_real_epigraph]
    have hepigraph : {p : E × ℝ | (⊥ : EReal) ≤ (p.2 : EReal)} = Set.univ := by
      ext p
      simp
    rw [hepigraph]
    exact (convex_univ : Convex ℝ (Set.univ : Set (E × ℝ)))
  by_cases htop : c = ⊤
  · rw [htop, is_convex_function_iff_convex_real_epigraph]
    have hepigraph : {p : E × ℝ | (⊤ : EReal) ≤ (p.2 : EReal)} = (∅ : Set (E × ℝ)) := by
      ext p
      simp
    rw [hepigraph]
    exact (convex_empty : Convex ℝ (∅ : Set (E × ℝ)))
  have hfinite : c = (((c.toReal : ℝ)) : EReal) := by
    symm
    exact EReal.coe_toReal htop hbot
  rw [hfinite, is_convex_function_iff_convex_real_epigraph]
  have hepigraph :
      {p : E × ℝ | (((c.toReal : ℝ) : EReal)) ≤ (p.2 : EReal)} =
        Set.univ ×ˢ Set.Ici c.toReal := by
    ext p
    simp
  rw [hepigraph]
  exact convex_univ.prod (convex_Ici _)

private lemma affinePairingSubReal_closed_and_convex (x : E) (c : ℝ) :
    LowerSemicontinuous
        (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - (c : EReal))) ∧
      is_convex_function
        (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - (c : EReal))) := by
  constructor
  · have hcont :
        Continuous (fun y : E ↦ (((((toDualMap ℝ E x) y) - c : ℝ) : EReal))) := by
      exact (continuous_coe_real_ereal.comp (((toDualMap ℝ E x).continuous).sub continuous_const))
    have hslice :
        LowerSemicontinuous (fun y : E ↦ (((((toDualMap ℝ E x) y) - c : ℝ) : EReal))) := by
      exact hcont.lowerSemicontinuous
    simpa [EReal.coe_sub] using hslice
  · have hconst :
        is_convex_function (fun _ : E ↦ (((-c : ℝ) : EReal))) :=
      isConvexFunction_erealConst (((-c : ℝ) : EReal))
    have hsum :
        is_convex_function
          ((fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal))) +
            fun _ : E ↦ (((-c : ℝ) : EReal))) := by
      exact
        is_convex_function_pointwise_add
          (Function.toEReal_isConvexFunction
            (LinearMap.convexOn (toDualMap ℝ E x).toLinearMap convex_univ))
          hconst
          (fun y ↦ by simp)
          (fun y ↦ by simp)
    simpa [Pi.add_apply, sub_eq_add_neg] using hsum

private lemma affinePairingMinusValue_closed_and_convex (f : E → EReal) (x : E) :
    LowerSemicontinuous (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - f x)) ∧
      is_convex_function (fun y : E ↦ ((((toDualMap ℝ E x) y : ℝ) : EReal) - f x)) := by
  by_cases hbot : f x = ⊥
  · simpa [hbot] using
      (show LowerSemicontinuous (fun _ : E ↦ (⊤ : EReal)) ∧
          is_convex_function (fun _ : E ↦ (⊤ : EReal)) from
        ⟨lowerSemicontinuous_const, isConvexFunction_erealConst ⊤⟩)
  by_cases htop : f x = ⊤
  · simpa [htop] using
      (show LowerSemicontinuous (fun _ : E ↦ (⊥ : EReal)) ∧
          is_convex_function (fun _ : E ↦ (⊥ : EReal)) from
        ⟨lowerSemicontinuous_const, isConvexFunction_erealConst ⊥⟩)
  have hfinite : f x = ((((f x).toReal : ℝ)) : EReal) := by
    symm
    exact EReal.coe_toReal htop hbot
  rw [hfinite]
  exact affinePairingSubReal_closed_and_convex x (f x).toReal

/-- The primal Fenchel conjugate of an extended-real-valued function on a real inner-product space is lower semicontinuous and convex. -/
public theorem conjugate_function_closed_and_convex (f : E → EReal) :
    LowerSemicontinuous (conjugate_function_primal f) ∧
      is_convex_function (conjugate_function_primal f) := by
  rw [primalConjugate_eq_iSup]
  constructor
  · exact lowerSemicontinuous_iSup fun x ↦ (affinePairingMinusValue_closed_and_convex f x).1
  · exact is_convex_function_iSup fun x ↦ (affinePairingMinusValue_closed_and_convex f x).2

/-- The primal Fenchel conjugate is lower semicontinuous. -/
public theorem conjugate_function_lowerSemicontinuous (f : E → EReal) :
    LowerSemicontinuous (conjugate_function_primal f) :=
  (conjugate_function_closed_and_convex f).1

/-- The primal Fenchel conjugate is convex in the extended-real epigraph sense. -/
public theorem conjugate_function_convex (f : E → EReal) :
    is_convex_function (conjugate_function_primal f) :=
  (conjugate_function_closed_and_convex f).2

end
