/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Coproducts of Triangles

This leaf constructs the objectwise coproduct of a family of triangles.  The
construction is independent of distinguishedness; the latter is a separate
proposition-level theorem under the pretriangulated hypotheses.
-/

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe w v u

namespace CategoryTheory.Pretriangulated

variable {I : Type w} {D : Type u} [Category.{v} D] [HasShift D ℤ]

/-- Stacks 0CRG: the objectwise coproduct triangle of a family `T`.

Its three objects are the chosen coproducts of the corresponding objects of
`T`; its third morphism lands in the shift of the coproduct of the first
objects, so no choice of a coproduct of shifted objects is part of the data. -/
@[stacks 0CRG]
def coproductTriangle (T : I → Triangle D)
    [HasCoproduct (fun i ↦ (T i).obj₁)] [HasCoproduct (fun i ↦ (T i).obj₂)]
    [HasCoproduct (fun i ↦ (T i).obj₃)] : Triangle D :=
  Triangle.mk
    (Sigma.desc (fun i ↦ (T i).mor₁ ≫ Sigma.ι (fun j ↦ (T j).obj₂) i))
    (Sigma.desc (fun i ↦ (T i).mor₂ ≫ Sigma.ι (fun j ↦ (T j).obj₃) i))
    (Sigma.desc (fun i ↦ (T i).mor₃ ≫ (Sigma.ι (fun j ↦ (T j).obj₁) i)⟦(1 : ℤ)⟧'))

section Distinguished

variable [HasZeroObject D] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

end Distinguished

end CategoryTheory.Pretriangulated
