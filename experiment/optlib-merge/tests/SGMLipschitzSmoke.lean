import ReasLib
import experiment.«optlib-merge».tests.SGMLipschitzRecovery
noncomputable section
open Set InnerProductSpace OptlibRecovery.SGMLipschitz OptlibRecovery.SubgradientView

-- The shared forward theorem works on a general normed space without an inner product.
example {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E→ℝ} {G:NNReal}
    (hne:∀x,(subdifferentialAt f x).Nonempty)
    (hb:∀{x}{p:StrongDual ℝ E},p∈subdifferentialAt f x→‖p‖≤G) : LipschitzWith G f :=
  lipschitzWith_of_subdifferentialAt_norm_le hne (@hb)

-- No completeness is available in these two norm-bound consumers.
example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c:ℝ)
    {x g:E} (hg:g∈SubderivAt (fun _:E=>c) x) : ‖g‖≤(0:ℝ) :=
  Lipschitz_to_bounded_subgradient (LipschitzWith.const c) hg
example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x g:E} (hg:g∈SubderivAt (fun u:E=>‖u‖) x) : ‖g‖≤(1:ℝ) :=
  Lipschitz_to_bounded_subgradient (G:=1) lipschitzWith_one_norm hg

-- A zero bound implies equality of every pair of objective values.
example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f:E→ℝ} (hf:ConvexOn ℝ univ f) (hc:ContinuousOn f univ)
    (hb:∀{x g:E},g∈SubderivAt f x→‖g‖≤(0:ℝ)) (x y:E) : f x=f y := by
  have hl := bounded_subgradient_to_Lipschitz (G:=0) hf hc (@hb)
  apply dist_eq_zero.mp
  exact le_antisymm (by simpa using hl.dist_le_mul x y) dist_nonneg

example {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f:E→ℝ} {G:NNReal} (hf:ConvexOn ℝ univ f) (hc:ContinuousOn f univ) :
    (∀{x g:E},g∈SubderivAt f x→‖g‖≤G) ↔ LipschitzWith G f :=
  bounded_subgradient_iff_Lipschitz hf hc
