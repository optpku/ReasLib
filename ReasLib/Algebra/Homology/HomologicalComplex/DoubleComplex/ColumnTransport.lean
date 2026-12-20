/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomologicalBicomplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Transporting a Double Complex Across Column Isomorphisms

This leaf transports the horizontal differential of a double complex through a family of
isomorphisms of its columns.  It is independent of resolutions, boundedness, totalization, and
any particular choice of complex shape.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u w₁ w₂

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {I₁ : Type w₁} {I₂ : Type w₂}
variable {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}

namespace Column.Transport

/-- 015J: the horizontal differential transported from `K` to a family of isomorphic columns. -/
@[stacks 015J "transported horizontal differential"]
noncomputable def d
    (K : HomologicalComplex₂ C c₁ c₂)
    {L : I₁ → HomologicalComplex C c₂}
    (e : ∀ p, L p ≅ K.X p) (p r : I₁) :
    L p ⟶ L r :=
  (e p).hom ≫ K.d p r ≫ (e r).inv

end Column.Transport

end HomologicalComplex₂
