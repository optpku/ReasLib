/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import ReasLib.Analysis.InverseProblems.Regularization

/-!
# Convergence and linearity of regularization families

Vogel's definition describes convergence on the range of a forward operator
and bounded linearity of the reconstruction operators.
-/

open Filter
open scoped Topology

universe u v w x

/- vogel | Chap02.Definition_2_18 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Definition_2_18

Definition 2.18 (1). A regularization family `R` converges to `Rstar` along `K.range`
if each `R α` is continuous and every sequence `gSeq` converging in `H₂` to `g : K.range`
admits a parameter sequence `αSeq` with `R (αSeq n) (gSeq n) → Rstar g`.
-/
#check (@_root_.FilterRegularization.ConvergesTo :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (R : ι → H₂ → H₁) (Rstar : K.range → H₁), Prop)

#check (@_root_.FilterRegularization.ConvergesTo.ofContinuousAndSeq :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (R : ι → H₂ → H₁) (Rstar : K.range → H₁)
    (hcont : ∀ α : ι, Continuous (R α))
    (hseq : ∀ g : K.range, ∀ gSeq : ℕ → H₂,
      Tendsto gSeq atTop (𝓝 (g : H₂)) →
        ∃ αSeq : ℕ → ι,
          Tendsto (fun n ↦ R (αSeq n) (gSeq n)) atTop (𝓝 (Rstar g))),
    FilterRegularization.ConvergesTo K R Rstar)

#check (@_root_.FilterRegularization.convergesTo_iff :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    (K : H₁ →L[𝕜] H₂) (R : ι → H₂ → H₁) (Rstar : K.range → H₁),
    FilterRegularization.ConvergesTo K R Rstar ↔
      (∀ α : ι, Continuous (R α)) ∧
        ∀ g : K.range, ∀ gSeq : ℕ → H₂,
          Tendsto gSeq atTop (𝓝 (g : H₂)) →
            ∃ αSeq : ℕ → ι,
              Tendsto (fun n ↦ R (αSeq n) (gSeq n)) atTop (𝓝 (Rstar g)))

/- Definition 2.18 (2). A regularization family `R` is linear if each `R α` is a bounded
linear operator. -/
#check (@_root_.FilterRegularization.IsLinear :
  ∀ {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    (𝕜 : Type u) [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] (R : ι → H₂ → H₁), Prop)

#check (@_root_.FilterRegularization.isLinear_iff :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] (R : ι → H₂ → H₁),
    FilterRegularization.IsLinear 𝕜 R ↔ ∀ α : ι, IsBoundedLinearMap 𝕜 (R α))

#check (@_root_.FilterRegularization.IsLinear.toContinuousLinearMapFamily :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    {R : ι → H₂ → H₁} (hR : FilterRegularization.IsLinear 𝕜 R),
    ι → H₂ →L[𝕜] H₁)

#check (@_root_.FilterRegularization.IsLinear.ofContinuousLinearMapFamily :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] (S : ι → H₂ →L[𝕜] H₁),
    FilterRegularization.IsLinear 𝕜 (fun α x ↦ S α x))

#check (@_root_.FilterRegularization.IsLinear.toContinuousLinearMapFamily_apply :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    {R : ι → H₂ → H₁} (hR : FilterRegularization.IsLinear 𝕜 R) (α : ι) (x : H₂),
    FilterRegularization.IsLinear.toContinuousLinearMapFamily hR α x = R α x)

#check (@_root_.FilterRegularization.isLinear_iff_existsFamily :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂] (R : ι → H₂ → H₁),
    FilterRegularization.IsLinear 𝕜 R ↔
      ∃ S : ι → H₂ →L[𝕜] H₁, ∀ α : ι, R α = S α)

#check (@_root_.FilterRegularization.IsLinear.continuous :
  ∀ {𝕜 : Type u} {H₁ : Type v} {H₂ : Type w} {ι : Type x}
    [RCLike 𝕜] [NormedAddCommGroup H₁] [NormedSpace 𝕜 H₁]
    [NormedAddCommGroup H₂] [NormedSpace 𝕜 H₂]
    {R : ι → H₂ → H₁} (hR : FilterRegularization.IsLinear 𝕜 R) (α : ι),
    Continuous (R α : H₂ → H₁))
