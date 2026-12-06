/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InnerProductSpace.WeakSemicontinuity
public import ReasLib.Topology.Semicontinuity.EReal

/-!
# Sequential weak lower semicontinuity

This module records the sequential criterion for real-valued functionals on real inner product
spaces and the implication from lower semicontinuity in the weak topology.
-/

universe u v

/- vogel | Chap02.Definition_2_24 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_24
A functional `J : H → ℝ` is weakly lower semicontinuous if
`J fStar ≤ Filter.liminf (fun n ↦ (J (f n) : EReal)) Filter.atTop` whenever `f` converges
weakly to `fStar`. This is the ordinary sequence liminf, taken in `EReal` to allow `+∞`.
-/
#check (@_root_.weakLowerSemicontinuous_iff :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : H → ℝ},
    weakLowerSemicontinuous J ↔
      ∀ {f : ℕ → H} {fStar : H}, weakSeqTendsto f fStar →
        (J fStar : EReal) ≤ Filter.liminf (fun n ↦ (J (f n) : EReal)) Filter.atTop)

#check (@_root_.weakLowerSemicontinuous :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H], (H → ℝ) → Prop)

/- Lower semicontinuity at a point gives an extended-real liminf bound along any filter
and map converging to that point. -/
#check (@_root_.LowerSemicontinuousAt.leLiminfEReal_of_tendsto :
  ∀ {α : Type u} {ι : Type v} [TopologicalSpace α]
    {f : α → ℝ} {x : α} {u : ι → α} {F : Filter ι},
    LowerSemicontinuousAt f x → Filter.Tendsto u F (nhds x) →
      (f x : EReal) ≤ Filter.liminf (fun i ↦ (f (u i) : EReal)) F)

/- A lower semicontinuous functional on the weak space is sequentially weakly lower
semicontinuous when pulled back along `toWeakSpace`. -/
#check (@_root_.LowerSemicontinuous.weakLowerSemicontinuous :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : WeakSpace ℝ H → ℝ},
    LowerSemicontinuous J → weakLowerSemicontinuous (fun f : H ↦ J (toWeakSpace ℝ H f)))

/- A functional on the original space is sequentially weakly lower semicontinuous if its
transport to the weak space along the inverse equivalence is lower semicontinuous. -/
#check (@_root_.weakLowerSemicontinuous_of_lowerSemicontinuousWeakSpace :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : H → ℝ},
    LowerSemicontinuous (fun x : WeakSpace ℝ H ↦ J ((toWeakSpace ℝ H).symm x)) →
      weakLowerSemicontinuous J)
