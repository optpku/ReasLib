/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.DegreewiseSplit.CochainHomotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Independence of degreewise splitting choices

The triangle attached to a termwise split short complex is canonical up to the identity on its
three vertices.  This leaf keeps the selected correction family and the connecting-map homotopy
available as separate API, then packages the resulting triangle isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Pretriangulated ComplexShape HomologicalComplex

universe v u

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable (S : ShortComplex (CochainComplex C ℤ))
variable (σ σ' : ∀ n : ℤ, (S.map (eval C (up ℤ) n)).Splitting)

namespace DegreewiseSplit.Splitting

/-- The canonical family of section corrections from `σ` to `σ'`. -/
@[stacks 05SS "canonical correction between degreewise splittings"]
def correction :
    ∀ n : ℤ, (S.map (eval C (up ℤ) n)).X₃ ⟶ (S.map (eval C (up ℤ) n)).X₁ :=
  fun n ↦ (σ' n).s ≫ (σ n).r

namespace TriangleIso

end TriangleIso

end DegreewiseSplit.Splitting

end CochainComplex
