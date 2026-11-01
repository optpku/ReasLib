import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Example_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap02.FunctionToEReal
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Theorem_2_6
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_1
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_19
import FirstOrderMethodsOptimization_Beck_2017.Chap03.Theorem_3_3
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Definition_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_1
import FirstOrderMethodsOptimization_Beck_2017.Chap04.Theorem_4_11
import FirstOrderMethodsOptimization_Beck_2017.Chap05.ConjugateFunctionStrongDual
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Definition_9_2
import FirstOrderMethodsOptimization_Beck_2017.Chap09.Text_9_4
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Proposition_3_14
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap03.Theorem_3_13
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap04.Theorem_4_2
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap05.Theorem_5_26
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap09.Definition_9_3
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

open InnerProductSpace (toDualMap)
open scoped Gradient

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ω : E → EReal} {C : Set E} {σ : ℝ} {xk xNext gradf : E} {t : ℝ}

/-
Text 9.4 is `source-facing` in the Chapter 9 mirror-descent API. Domain sampling in the relevant
convex-analysis layer points to these existing owners:
- the Definition 9.2 Bregman-potential owner `IsBregmanPotentialOn ω C σ`;
- the Definition 9.2 Bregman-distance formula for the step objective;
- Chapter 3's owner `subdifferential` / `subdifferential_domain` for the constrained optimality
  condition;
- Chapter 4's Fenchel owner `conjugate_function` together with the conjugate-side bridge used to
  pass from constrained subgradient membership to the gradient of the conjugate.

The right abstraction layer is therefore:
- `source-facing`: the canonical Chapter 9 owner `mirror_descent_update_objective` for the mirror
  step over `C`, together with the textbook conjugate conclusion
  `x⁺ = ∇ ω̃∗(∇ω(xᵏ) - t g_f)`;
- `core/canonical`: the constrained potential `ω̃ = ω + δ_ C`;
- `bridge/view`: the Bregman-distance rewrite of the update objective, together with the
  intermediate constrained-subgradient and conjugate-subdifferential formulations.

The primitive data are the Definition 9.2 owner `IsBregmanPotentialOn ω C σ` and the current-point
hypothesis `xk ∈ C ∩ dom(∂ ω)`. The constrained potential and conjugate-side formulations are
derived API from those assumptions; they should not replace the source-facing mirror step as the
main public statement. -/

-- Proof sketch: expand `mirror_descent_update_objective_apply`, rewrite `B[ω] x xk` with
-- `bregmanDistance_def`, and cancel the `x`-independent constant
-- `⟪∇ω(xk), xk⟫ - ω(xk)`.
/- The Chapter 9 owner `mirror_descent_update_objective` differs from the textbook Bregman-form
mirror-step objective only by the constant `⟪∇ω(x^k), x^k⟫ - ω(x^k)`. -/
lemma toDualMap_mem_subdifferential_primalConjugate_iff_eval_mem_subdifferential_conjugate
    {f : E → EReal}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hfinite : ∀ z : E, (f∗) z ≠ ⊥ ∧ (f∗) z < ⊤)
    {x g : E} :
    ((toDualMap ℝ E x : Module.Dual ℝ E) ∈
        ∂ (fun y : E ↦ (((f∗) y).toReal : EReal))(g)) ↔
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(toDualMap ℝ E g) := by
  let fStarReal : E → EReal := fun z ↦ (((f∗) z).toReal : EReal)
  have hfStarReal_eq (z : E) : fStarReal z = (f∗) z := by
    -- The finiteness hypothesis lets us stay on one `EReal` spelling for the primal conjugate.
    simpa [fStarReal] using
      (EReal.coe_toReal (ne_of_lt (hfinite z).2) (hfinite z).1)
  have hfStarReal_proper : IsProperExtendedRealFunction fStarReal := by
    -- The real-lifted primal conjugate is everywhere finite, hence proper.
    constructor
    · intro z
      simp [fStarReal]
    · refine ⟨g, ?_⟩
      rw [mem_effective_domain, hfStarReal_eq]
      exact (hfinite g).2
  have hleft :
      ((toDualMap ℝ E x : Module.Dual ℝ E) ∈ ∂ fStarReal(g)) ↔
        IsMaxOn
          (fun z : E ↦ (((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ) : EReal) - fStarReal z)
          Set.univ
          g := by
    have hpair :
        ((toDualMap ℝ E x : Module.Dual ℝ E) ∈ ∂ fStarReal(g)) ↔
          ((((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ)) : EReal) =
            fStarReal g + conjugate_function fStarReal (toDualMap ℝ E x) := by
      -- Route correction: rewrite subgradient membership to the Fenchel equality first.
      simpa using
        (pairingEqAddConjugate_iff_memSubdifferential_ofProper
          (f := fStarReal) hfStarReal_proper g (toDualMap ℝ E x)).symm
    have hsub :
        ((((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ)) : EReal) =
            fStarReal g + conjugate_function fStarReal (toDualMap ℝ E x) ↔
          conjugate_function fStarReal (toDualMap ℝ E x) =
            ((((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ)) : EReal) - fStarReal g := by
      have hpair_ne_top :
          ((((toDualMap ℝ E x : Module.Dual ℝ E) g : ℝ)) : EReal) ≠ ⊤ :=
        EReal.coe_ne_top _
      have hconj_ne_bot :
          conjugate_function fStarReal (toDualMap ℝ E x) ≠ ⊥ :=
        conjugate_function_ne_bot_of_proper fStarReal hfStarReal_proper (toDualMap ℝ E x)
      -- Move the conjugate term to the right so Theorem 4.11 applies directly.
      simpa [add_comm] using
        (eqAddIffLeftEqSubOfNeBot
          hconj_ne_bot (hfStarReal_proper.ne_bot g) hpair_ne_top)
    exact hpair.trans <|
      hsub.trans <|
        (conjugate_function_eq_iff_isMaxOn_pairing_sub_function
          fStarReal g (toDualMap ℝ E x))
  have hright :
      Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(toDualMap ℝ E g) ↔
        IsMaxOn
          (fun y : Module.Dual ℝ E ↦ (y x : EReal) - conjugate_function f y)
          Set.univ
          (toDualMap ℝ E g : Module.Dual ℝ E) := by
    have hmem :
        Module.Dual.eval ℝ E x ∈ ∂ (conjugate_function f)(toDualMap ℝ E g) ↔
          (toDualMap ℝ E g : Module.Dual ℝ E) ∈ ∂ f(x) := by
      constructor
      · intro hy
        exact
          mem_subdifferential_of_eval_mem_subdifferential_conjugate
            hf_proper hf_closed hf_convex hy
      · intro hy
        exact eval_mem_subdifferential_conjugate_of_mem_subdifferential hf_proper hy
    have hpair :
        (toDualMap ℝ E g : Module.Dual ℝ E) ∈ ∂ f(x) ↔
          ((((toDualMap ℝ E g : Module.Dual ℝ E) x : ℝ)) : EReal) =
            f x + conjugate_function f (toDualMap ℝ E g) := by
      -- The primal Fenchel equality packages the subgradient witness on the original owner.
      simpa using
        (pairingEqAddConjugate_iff_memSubdifferential_ofProper
          hf_proper x (toDualMap ℝ E g)).symm
    have hsub :
        ((((toDualMap ℝ E g : Module.Dual ℝ E) x : ℝ)) : EReal) =
            f x + conjugate_function f (toDualMap ℝ E g) ↔
          f x =
            ((((toDualMap ℝ E g : Module.Dual ℝ E) x : ℝ)) : EReal) -
              conjugate_function f (toDualMap ℝ E g) := by
      have hpair_ne_top :
          ((((toDualMap ℝ E g : Module.Dual ℝ E) x : ℝ)) : EReal) ≠ ⊤ :=
        EReal.coe_ne_top _
      have hconj_ne_bot :
          conjugate_function f (toDualMap ℝ E g) ≠ ⊥ :=
        conjugate_function_ne_bot_of_proper f hf_proper (toDualMap ℝ E g)
      -- This is the normal form expected by the dual argmax bridge for `f`.
      exact
        (eqAddIffLeftEqSubOfNeBot
          (hf_proper.ne_bot x) hconj_ne_bot hpair_ne_top)
    exact hmem.trans <|
      hpair.trans <|
      hsub.trans <|
        (self_eq_pairing_sub_conjugate_iff_isMaxOn_dual_of_proper_closed_convex
          f hf_proper hf_closed hf_convex x (toDualMap ℝ E g))
  have htoDualMap_surjective :
      Function.Surjective (fun z : E ↦ (toDualMap ℝ E z : Module.Dual ℝ E)) := by
    intro y
    refine ⟨(InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap y), ?_⟩
    ext u
    -- Finite dimensionality identifies the algebraic dual with the Riesz image of a primal vector.
    simp
  have hmax_equiv :
      IsMaxOn
          (fun z : E ↦ (((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ) : EReal) - fStarReal z)
          Set.univ
          g ↔
        IsMaxOn
          (fun y : Module.Dual ℝ E ↦ (y x : EReal) - conjugate_function f y)
          Set.univ
          (toDualMap ℝ E g : Module.Dual ℝ E) := by
    have hobjective_eq (z : E) :
        ((((toDualMap ℝ E x : Module.Dual ℝ E) z : ℝ)) : EReal) - fStarReal z =
          ((toDualMap ℝ E z : Module.Dual ℝ E) x : EReal) -
            conjugate_function f (toDualMap ℝ E z) := by
      -- Both argmax objectives are the same after rewriting the primal conjugate through the
      -- Riesz map and commuting the inner product.
      rw [hfStarReal_eq z, conjugate_function_primal_apply]
      simp [InnerProductSpace.toDualMap_apply_apply, real_inner_comm]
    rw [isMaxOn_univ_iff, isMaxOn_univ_iff]
    constructor
    · intro hgmax y
      rcases htoDualMap_surjective y with ⟨z, hz⟩
      -- After the Riesz change of variables, the two argmax objectives are identical.
      have htarget :
          ((toDualMap ℝ E z : Module.Dual ℝ E) x : EReal) -
              conjugate_function f (toDualMap ℝ E z) ≤
            ((toDualMap ℝ E g : Module.Dual ℝ E) x : EReal) -
              conjugate_function f (toDualMap ℝ E g) := by
        rw [← hobjective_eq z, ← hobjective_eq g]
        exact hgmax z
      simpa [hz] using htarget
    · intro hymax z
      -- The reverse implication is the same normalization read from right to left.
      have htarget :
          ((toDualMap ℝ E z : Module.Dual ℝ E) x : EReal) -
              conjugate_function f (toDualMap ℝ E z) ≤
            ((toDualMap ℝ E g : Module.Dual ℝ E) x : EReal) -
              conjugate_function f (toDualMap ℝ E g) :=
        hymax (toDualMap ℝ E z : Module.Dual ℝ E)
      rw [hobjective_eq z, hobjective_eq g]
      exact htarget
  exact hleft.trans <| hmax_equiv.trans hright.symm

/- Helper for Text 9.4: pulling the conjugate subdifferential back along the Riesz map turns
evaluation functionals into Euclidean subgradients of the primal conjugate. -/
lemma evalMemSubdifferentialConjugate_iff_memEuclideanSubdifferentialAt_primalConjugate
    {f : E → EReal}
    (hf_proper : IsProperExtendedRealFunction f)
    (hf_closed : LowerSemicontinuous f)
    (hf_convex : is_convex_function f)
    (hfinite : ∀ y : E, (f∗) y ≠ ⊥ ∧ (f∗) y < ⊤)
    {x g : E} :
    Module.Dual.eval ℝ E x ∈ subdifferential (conjugate_function f) (toDualMap ℝ E g) ↔
      x ∈ innerProductSubdifferentialAt (fun y : E ↦ ((f∗) y).toReal) g := by
  -- Route correction: keep the owner Fenchel bridge separate from the Euclidean bookkeeping.
  rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential]
  exact
    (toDualMap_mem_subdifferential_primalConjugate_iff_eval_mem_subdifferential_conjugate
      hf_proper hf_closed hf_convex hfinite).symm

-- Proof sketch: because `hω.subset_effective_domain` puts `C` inside `effective_domain ω` and
-- `hω.toIsProperExtendedRealFunction` rules out
-- `⊥`, the owner objective
-- `mirror_descent_update_objective (fun y ↦ (ω y).toReal) xk gradf t` on `C` agrees, up to the
-- constant from `isMinOn_mirror_descent_update_objective_iff_isMinOn_bregman_form`, with the
-- unconstrained extended-real objective
-- `x ↦ (ω + δ_C)(x) - ⟪∇ω(xk) - t g_f, x⟫`. Fermat's rule for that constrained potential therefore
-- gives the textbook optimality condition
-- `∇ω(xk) - t g_f ∈ ∂ (ω + δ_C) (x⁺)`, expressed on the chapter's continuous-dual bridge
-- notation `∂ₛ (ω + δ_C)(x⁺)`.
/- Helper for Text 9.4: if `hω : IsBregmanPotentialOn ω C σ` and `x^k ∈ C ∩ dom(∂ ω)`, then the
Chapter 9 mirror-descent step, encoded in Lean as
`x⁺ ∈ C ∧ IsMinOn (mirror_descent_update_objective ((fun y ↦ (ω y).toReal)) x^k g_f t) C x⁺`,
is equivalent to the constrained subgradient condition
`∇ω(x^k) - t g_f ∈ ∂ (ω + δ_C)(x⁺)`. -/
end
