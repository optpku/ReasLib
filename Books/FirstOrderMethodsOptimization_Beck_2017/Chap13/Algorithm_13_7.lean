import FirstOrderMethodsOptimization_Beck_2017.Chap02.Definition_2_1
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_6
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Definition_6_7
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_16
import FirstOrderMethodsOptimization_Beck_2017.Chap13.Definition_13_17
import ReasLib.Optimization.Algorithms.ConditionalGradient.Block

noncomputable section

universe v

open scoped Gradient

section

variable {ι : Type v} [Fintype ι] {Ei : ι → Type v}
variable [∀ i, NormedAddCommGroup (Ei i)]
variable [∀ i, InnerProductSpace ℝ (Ei i)]

/- Algorithm 13.7: a realized randomized generalized block conditional-gradient trajectory records
initialization in the effective domain, sampled-block minimization, and the singleton-block update
for the supplied iterate sequence, sampled indices, selected points, and stepsizes. -/
#check (_root_.is_randomized_generalized_block_conditional_gradient_trajectory :
  (g : (i : ι) → Ei i → EReal) →
  (block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i) →
  (x : ℕ → PiLp 2 Ei) → (sampled_block : ℕ → ι) →
  (point : (k : ℕ) → Ei (sampled_block k)) →
  (t : ℕ → Set.Icc (0 : ℝ) 1) → Prop)

/- Algorithm 13.7: a randomized generalized block conditional-gradient trajectory starts from a
point of the effective domain of the separable penalty. -/
#check (_root_.is_randomized_generalized_block_conditional_gradient_trajectory_zero :
  ∀ {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → PiLp 2 Ei} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1},
    is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t →
    x 0 ∈ effective_domain (PiLp.separableSum g))

/- Algorithm 13.7: at every iteration the selected point minimizes the linearized subproblem for
the sampled block. -/
#check (_root_.is_randomized_generalized_block_conditional_gradient_trajectory_argmin :
  ∀ {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → PiLp 2 Ei} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1},
    is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t →
    ∀ k : ℕ,
      point k ∈ partial_conditional_gradient_argmin g block_gradient (x k) (sampled_block k))

/- Algorithm 13.7: each iterate is updated only in the sampled block by the stepsize-scaled
displacement toward the selected point. -/
#check (_root_.is_randomized_generalized_block_conditional_gradient_trajectory_step :
  ∀ {g : (i : ι) → Ei i → EReal}
    {block_gradient : (i : ι) → ((j : ι) → Ei j) → Ei i}
    {x : ℕ → PiLp 2 Ei} {sampled_block : ℕ → ι}
    {point : (k : ℕ) → Ei (sampled_block k)} {t : ℕ → Set.Icc (0 : ℝ) 1},
    is_randomized_generalized_block_conditional_gradient_trajectory
      g block_gradient x sampled_block point t →
    ∀ k : ℕ,
      x (k + 1) =
        x k + 𝒰[sampled_block k] ((t k : ℝ) • (point k - x k (sampled_block k))))

end
