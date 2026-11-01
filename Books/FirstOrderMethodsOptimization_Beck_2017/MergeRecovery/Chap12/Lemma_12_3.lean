import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_4
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_12
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_15
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_1
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Definition_5_16
import FirstOrderMethodsOptimization_Beck_2017.Chap05.Lemma_5_20
import FirstOrderMethodsOptimization_Beck_2017.Chap10.Example_10_44
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_1_1
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_5
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Lemma_12_3
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Theorem_5_24
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Theorem_5_25
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap06.Theorem_6_45
import Mathlib.Analysis.InnerProductSpace.Adjoint
import ReasLib.MergeRecovery.PrivateAccess

universe u v

noncomputable section

open InnerProductSpace (toDualMap)

/- Lemma 12.3 is `bridge/view`: Definition 12.5 already owns the source-facing Chapter 12 terms
`F(y) = f*(Aᵀ y)` and `G(y) = g*(-y)` on the dual space, while this file exposes their primal-space
formulas and analytic properties needed downstream. The `G`-side bridge evaluates the owner along
the Riesz map `toDualMap ℝ Y`, and the `F`-side bridge additionally uses `A.adjoint` to express the
textbook transpose pullback on the primal Hilbert space. Finite-dimensional hypotheses appear only
where the Chapter 5 conjugate-smoothness or conjugate-properness API requires them. -/

section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/- Evaluating the Chapter 12 owner `F(y) = f*(Aᵀ y)` on the primal-space variable `y` gives the
primal-space formula `(f∗) (A.adjoint y)`. -/
lemma source0_mem_subdifferential_of_memEuclideanSubdifferentialAt_primalConjugate
    (f : E → EReal)
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hfinite : ∀ z : E, (f∗) z ≠ ⊥ ∧ (f∗) z < ⊤)
    {x g : E}
    (hx : x ∈ innerProductSubdifferentialAt (fun y : E ↦ ((f∗) y).toReal) g) :
    (toDualMap ℝ E g : Module.Dual ℝ E) ∈ ∂ f(x) := by
  let fStarLift : E → EReal := fun z ↦ (((f∗) z).toReal : EReal)
  have hfStarLift_eq (z : E) : fStarLift z = (f∗) z := by
    -- Finite-valuedness lets us stay on the canonical `EReal` spelling of the primal conjugate.
    simpa [fStarLift] using
      (EReal.coe_toReal (ne_of_lt (hfinite z).2) (hfinite z).1)
  have hfStarLift_proper : IsProperExtendedRealFunction fStarLift := by
    -- The real lift of an everywhere-finite function is automatically proper.
    constructor
    · intro z
      simp [fStarLift]
    · refine ⟨g, ?_⟩
      rw [mem_effective_domain, hfStarLift_eq]
      exact (hfinite g).2
  have hx' : (toDualMap ℝ E x : Module.Dual ℝ E) ∈ ∂ fStarLift(g) := by
    -- Rewrite the Euclidean subgradient membership back to the owner subdifferential.
    rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential] at hx
    simpa [fStarLift] using hx
  have hpair :
      (((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ) : EReal) =
        fStarLift g + conjugate_function fStarLift (toDualMap ℝ E x) := by
    -- Fenchel--Young equality is the canonical starting point for the conjugate-side argmax view.
    exact
      (pairing_eq_add_conjugate_iff_mem_subdifferential_of_proper
        fStarLift hfStarLift_proper g (toDualMap ℝ E x)).2 hx'
  have hpair_ne_top :
      (((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ) : EReal) ≠ ⊤ :=
    EReal.coe_ne_top _
  have hconj_ne_bot :
      conjugate_function fStarLift (toDualMap ℝ E x) ≠ ⊥ :=
    conjugate_function_ne_bot_of_proper fStarLift hfStarLift_proper (toDualMap ℝ E x)
  have hconj_eq :
      conjugate_function fStarLift (toDualMap ℝ E x) =
        (((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ) : EReal) - fStarLift g := by
    -- Put Fenchel--Young equality into the argmax normal form expected by Theorem 4.12.
    exact
      (eq_add_iff_left_eq_sub_of_ne_bot
        hconj_ne_bot
        (hfStarLift_proper.ne_bot g)
        hpair_ne_top).mp
        (by simpa [add_comm] using hpair)
  have hmax_left :
      IsMaxOn
        (fun z : E ↦
          ((((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ)) : EReal) - fStarLift z)
        Set.univ
        g := by
    -- The primal-conjugate Fenchel equality is equivalent to primal argmax attainment at `g`.
    exact
      (conjugate_function_eq_iff_isMaxOn_pairing_sub_function
        fStarLift g (toDualMap ℝ E x)).mp hconj_eq
  have htoDualMap_surjective :
      Function.Surjective (fun z : E ↦ (toDualMap ℝ E z : Module.Dual ℝ E)) := by
    intro y
    refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap y), ?_⟩
    ext u
    simp
  have hobjective_eq (z : E) :
      ((((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ)) : EReal) - fStarLift z =
        ((toDualMap ℝ E z : Module.Dual ℝ E) x : EReal) -
          conjugate_function f (toDualMap ℝ E z) := by
    -- The two argmax objectives coincide after the Riesz change of variables.
    rw [hfStarLift_eq z, conjugate_function_primal_apply]
    simp [InnerProductSpace.toDualMap_apply_apply, real_inner_comm]
  have hmax_right :
      IsMaxOn
        (fun y : Module.Dual ℝ E ↦ (y x : EReal) - conjugate_function f y)
        Set.univ
        (toDualMap ℝ E g : Module.Dual ℝ E) := by
    -- Transfer the primal argmax statement to the dual argmax statement in Theorem 4.12.
    rw [isMaxOn_univ_iff] at hmax_left ⊢
    intro y
    rcases htoDualMap_surjective y with ⟨z, rfl⟩
    rw [← hobjective_eq z, ← hobjective_eq g]
    exact hmax_left z
  -- Theorem 4.12 converts the dual argmax statement back to the primal subgradient relation.
  exact
    (mem_subdifferential_iff_isMaxOn_affine_minus_conjugate
      f hf_proper hf_closed hf_convex x (toDualMap ℝ E g)).2 hmax_right

/- Lemma 12.3: if `f` is proper, closed, and `σ`-strongly convex, then its primal conjugate is
globally smooth with constant `1 / σ`. This is the identity-map core used to prove the Chapter 12
smoothness statement for `F(y) = f*(Aᵀ y)`. -/
end

section

variable {Y : Type v}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/- Evaluating the Chapter 12 owner `G(y) = g*(-y)` on the primal-space variable `y` gives the
primal-space formula `(g∗) (-y)`. -/
end

section

variable {E : Type u} {Y : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/- A consequence of Lemma 12.3 (3): under Assumption 12.1, the Chapter 12 dual term
`G(y) = g*(-y)` is proper. -/
end
