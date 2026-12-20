/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.DoldKan.FunctorGamma
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit
public import ReasLib.CategoryTheory.ShortComplex.FunctorCategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Applying `Γ₀` to degreewise split short complexes

A chosen splitting in each chain degree induces a chosen splitting after evaluating the
`Γ₀`-image in each simplicial degree.  The retraction and section are explicit maps assembled
from the canonical coproduct decomposition of `Γ₀`; only their splitting laws are proof debt.

@stack 0192
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.ShortComplex.DegreewiseSplitting

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteCoproducts C]
variable {S : ShortComplex (ChainComplex C ℕ)}

namespace mapΓ₀

/-- The pointwise retraction obtained by summing the chain-degree retractions over the canonical
coproduct decomposition of `Γ₀`. -/
@[stacks 0192 "Γ₀ retraction induced by a degreewise splitting"]
noncomputable def retraction (σ : DegreewiseSplitting S)
    (Δ : SimplexCategoryᵒᵖ) :
    (AlgebraicTopology.DoldKan.Γ₀.obj S.X₂).obj Δ ⟶
      (AlgebraicTopology.DoldKan.Γ₀.obj S.X₁).obj Δ :=
  (AlgebraicTopology.DoldKan.Γ₀.splitting S.X₂).desc Δ fun a ↦
    (σ a.1.unop.len).r ≫
      ((AlgebraicTopology.DoldKan.Γ₀.splitting S.X₁).cofan Δ).inj a

/-- The pointwise section obtained by summing the chain-degree sections over the canonical
coproduct decomposition of `Γ₀`. -/
@[stacks 0192 "Γ₀ section induced by a degreewise splitting"]
noncomputable def section_ (σ : DegreewiseSplitting S)
    (Δ : SimplexCategoryᵒᵖ) :
    (AlgebraicTopology.DoldKan.Γ₀.obj S.X₃).obj Δ ⟶
      (AlgebraicTopology.DoldKan.Γ₀.obj S.X₂).obj Δ :=
  (AlgebraicTopology.DoldKan.Γ₀.splitting S.X₃).desc Δ fun a ↦
    (σ a.1.unop.len).s ≫
      ((AlgebraicTopology.DoldKan.Γ₀.splitting S.X₂).cofan Δ).inj a

end mapΓ₀

namespace mapΓ₀

end mapΓ₀

end CategoryTheory.ShortComplex.DegreewiseSplitting
