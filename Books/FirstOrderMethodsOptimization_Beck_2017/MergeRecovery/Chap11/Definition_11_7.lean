import FirstOrderMethodsOptimization_Beck_2017.Chap06.Proposition_6_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap11.Definition_11_7
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap06.Theorem_6_30
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap11.Definition_11_4
import Mathlib.Analysis.Calculus.Gradient.Basic
import ReasLib.MergeRecovery.PrivateAccess

noncomputable section

universe u v

open scoped Gradient

section

variable {ι : Type u} {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)] [∀ i, InnerProductSpace ℝ (Ei i)]
variable [∀ i, ProperSpace (Ei i)]
variable (f : ((i : ι) → Ei i) → EReal) (g : (i : ι) → Ei i → EReal)
variable (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i)
variable (hg_proper : ∀ i, IsProperExtendedRealFunction (g i))
variable (hg_closed : ∀ i, LowerSemicontinuous (g i))
variable (hg_convex : ∀ i, is_convex_function (g i))

set_option quotPrecheck false in
local notation "BlockSpace" => ((j : ι) → Ei j)

/- The one-block prox-gradient point is the unique proximal point of `(1 / L) g_i` at
`x_i - (1 / L) • block_gradient i x`. -/
theorem source0_block_partial_prox_grad_point_eq_singleton_on_interior
    (L : PosReal) (i : ι) (x : BlockSpace) :
    prox[((((1 / L : PosReal) : EReal) • g i))]
      (x i - (1 / L : ℝ) • block_gradient i x) =
      {(source0_T[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i} := by
  exact source0_block_partial_prox_grad_point_eq_singleton
    g block_gradient hg_proper hg_closed hg_convex L i x

/- Evaluating the Chapter 11 owner `G_L^i` at an interior-domain point gives the residual
`L • (x_i - T_L^i(x))`. -/
@[simp] theorem source0_partial_gradient_mapping_apply
    (L : PosReal) (i : ι) (x : BlockSpace) :
    (source0_G[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i =
      (L : ℝ) •
        (x i -
          (source0_T[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i) := by
  exact source0_block_partial_gradient_mapping_def
    g block_gradient hg_proper hg_closed hg_convex L x i

/- Helper for Definition 11.7: when the `i`th block penalty is the zero function, the scaled
proximal mapping for that block is the singleton containing the translated gradient step. -/
theorem source0_block_partial_prox_grad_point_eq_gradient_step_of_block_penalty_eq_zero
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) (x : BlockSpace) :
    (source0_T[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i =
      x i - (1 / L : ℝ) • block_gradient i x := by
  -- Compare the two singleton descriptions of the same proximal set: the Chapter 11 singleton
  -- owner identifies it with `{T_L^i(x)}`, while the zero-penalty specialization identifies it
  -- with the translated gradient step.
  apply Set.singleton_injective
  calc
    {(source0_T[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i} =
        prox[((((1 / L : PosReal) : EReal) • g i))]
          (x i - (1 / L : ℝ) • block_gradient i x) := by
      symm
      exact source0_block_partial_prox_grad_point_eq_singleton_on_interior
        g block_gradient hg_proper hg_closed hg_convex L i x
    _ = {x i - (1 / L : ℝ) • block_gradient i x} := by
      exact scaled_zero_block_penalty_prox_eq_singleton
        g block_gradient L i hgi_zero x

/- Helper for Definition 11.7: the Chapter 11 one-block residual `G_L^i(x)` collapses to the
chosen block gradient when the `i`th block penalty is zero. -/
theorem source0_partial_gradient_mapping_apply_eq_block_gradient
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) (x : BlockSpace) :
    (source0_G[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i =
      block_gradient i x := by
  have hT :
      (source0_T[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i =
        x i - (1 / L : ℝ) • block_gradient i x := by
    exact source0_block_partial_prox_grad_point_eq_gradient_step_of_block_penalty_eq_zero
      g block_gradient hg_proper hg_closed hg_convex L i hgi_zero x
  have hL : ((L : ℝ) * (1 / L : ℝ)) = 1 := by
    field_simp [show (L : ℝ) ≠ 0 by exact (PosReal.coe_pos L).ne']
  -- Rewrite the residual by the explicit prox point from the previous helper, then collapse the
  -- scalar factor `L • ((1 / L) • ·)` to the identity.
  calc
    (source0_G[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i =
        (L : ℝ) •
          (x i -
            (source0_T[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i) := by
      rw [source0_partial_gradient_mapping_apply]
    _ = (L : ℝ) • ((1 / L : ℝ) • block_gradient i x) := by
      rw [hT]
      simp
    _ = block_gradient i x := by
      rw [smul_smul, hL, one_smul]

-- Proof sketch: extensionality on `interior (effective_domain f)` reduces the statement to the
-- proximal characterization of `T_L^i`; when `g i = 0`, the proximal point is the translated
-- point itself, so the residual collapses to `block_gradient i x`.
/- Definition 11.7: if the `i`th block penalty vanishes identically, then the `i`th partial
gradient mapping
namely `x ↦ (source0_G[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) x i`, coincides on
`interior (effective_domain f)` with the map `x ↦ block_gradient i x`, which encodes
`x ↦ ∇_i f(x)` in the standing block setup. -/
theorem source0_partial_gradient_mapping_eq_block_gradient_of_block_penalty_eq_zero
    (L : PosReal) (i : ι) (hgi_zero : g i = 0) :
    (fun x : interior (effective_domain f) ↦
      (source0_G[L; g, block_gradient, hg_proper, hg_closed, hg_convex]) (x : BlockSpace) i) =
      fun x : interior (effective_domain f) ↦ block_gradient i (x : BlockSpace) := by
  -- Function extensionality reduces the statement to the pointwise residual collapse proved
  -- above.
  funext x
  simpa using source0_partial_gradient_mapping_apply_eq_block_gradient
    g block_gradient hg_proper hg_closed hg_convex L i hgi_zero (x : BlockSpace)

end
