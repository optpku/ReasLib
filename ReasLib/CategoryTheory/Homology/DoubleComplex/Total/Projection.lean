/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Summand Projections on Total Complexes

This leaf provides the morphism from a total-complex degree to one chosen bidegree summand.  It is
dual in purpose to Mathlib's `ιTotal`, while remaining independent of a particular filtration,
coordinate convention, or spectral-sequence construction.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u v w₁ w₂ w

namespace HomologicalComplex₂

section

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I : Type w}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c : ComplexShape I}
variable [TotalComplexShape c₁ c₂ c] [DecidableEq I]
variable (K : HomologicalComplex₂ C c₁ c₂) [K.HasTotal c]

namespace Total

/-- The projection from total degree `n` to the bidegree `(i₁, i₂)` summand.

When `(i₁, i₂)` does not lie over `n`, this is the zero projection. -/
@[stacks 0130 "total-complex summand projection"]
noncomputable def πTotal (i₁ : I₁) (i₂ : I₂) (n : I) :
    (K.total c).X n ⟶ (K.X i₁).X i₂ :=
  K.totalDesc fun j₁ j₂ _ ↦
    @dite _ (j₁ = i₁) (Classical.propDecidable _) (fun h₁ ↦
      @dite _ (j₂ = i₂) (Classical.propDecidable _) (fun h₂ ↦
        (K.XXIsoOfEq _ _ _ h₁ h₂).hom) (fun _ ↦ 0)) (fun _ ↦ 0)

end Total

end

end HomologicalComplex₂
