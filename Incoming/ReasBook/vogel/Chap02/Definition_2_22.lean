/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.WeakConvergence

/-!
# Weak sequential convergence

A sequence in a real inner product space converges weakly when it converges in
the weak topology, equivalently when every continuous linear functional sends
it to a convergent scalar sequence with the corresponding limit. In a complete
space the Riesz representation theorem gives equivalent inner-product tests,
including the test obtained by centering at the proposed limit.
-/

universe u

open scoped InnerProductSpace

#check (_root_.weakSeqTendsto :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H], (ℕ → H) → H → Prop)

#check (_root_.weakSeqTendsto_iff :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℕ → H} {fStar : H},
    weakSeqTendsto f fStar ↔
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (f n)) Filter.atTop
        (nhds (toWeakSpace ℝ H fStar)))

#check (_root_.weakSeqTendsto_iff_forall_dual_apply_tendsto :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℕ → H} {fStar : H},
    weakSeqTendsto f fStar ↔
      ∀ ℓ : StrongDual ℝ H, Filter.Tendsto (fun n ↦ ℓ (f n)) Filter.atTop (nhds (ℓ fStar)))

/- vogel | Chap02.Definition_2_22 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_22
Definition 2.22. In a real Hilbert space, a sequence `f : ℕ → H` converges weakly to
`fStar` if and only if `⟪f n - fStar, g⟫_ℝ → 0` for every `g : H`.
-/
#check (_root_.WeakSpace.weakSeqTendsto_iff_forall_inner_sub_tendsto_zero :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℕ → H} {fStar : H},
    weakSeqTendsto f fStar ↔
      ∀ g : H, Filter.Tendsto (fun n ↦ ⟪f n - fStar, g⟫_ℝ) Filter.atTop (nhds 0))

#check (_root_.weakSeqTendsto_iff_forall_inner_tendsto :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℕ → H} {fStar : H},
    weakSeqTendsto f fStar ↔
      ∀ g : H,
        Filter.Tendsto (fun n ↦ ⟪f n, g⟫_ℝ) Filter.atTop (nhds (⟪fStar, g⟫_ℝ)))
