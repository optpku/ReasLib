/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.MapTotal

/-!
# Functors preserving unbounded total complexes

The total complex of a double complex is formed degreewise from coproducts over the fibres of
the total-degree map.  This file isolates the exact preservation hypothesis under which the
canonical comparison between mapping and totalizing is invertible.  In particular, it applies
to left adjoints without imposing a finite-support condition on the double complex.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂ w₁ w₂ w₁₂

namespace HomologicalComplex₂.Total.Map.Comparison

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]
variable {I₁ : Type w₁} {I₂ : Type w₂} {I₁₂ : Type w₁₂}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
variable (K : HomologicalComplex₂ C c₁ c₂) (c₁₂ : ComplexShape I₁₂)
variable [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂] [K.HasTotal c₁₂]
variable [((F.mapHomologicalComplex₂ c₁ c₂).obj K).HasTotal c₁₂]

/-- The precise condition that `F` preserves every coproduct used in the total degrees of `K`.
This is deliberately finer than preservation of all coproducts and does not require boundedness
or finite support. -/
@[stacks 0132 "total-degree coproduct preservation"]
abbrev PreservesTotalDegreeCoproducts : Prop :=
  ∀ n : I₁₂, PreservesColimit
    (Discrete.functor
      (K.toGradedObject.mapObjFun (ComplexShape.π c₁ c₂ c₁₂) n)) F

end HomologicalComplex₂.Total.Map.Comparison
