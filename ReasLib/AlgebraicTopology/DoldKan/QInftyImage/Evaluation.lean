/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.QInftyImage
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degreewise evaluation of the Dold--Kan projector image

Evaluation of the chain-level image of `QInfty` agrees with the categorical image of the
corresponding degree component.  This canonical layer is independent of the source-facing
finite-supremum presentation of degenerate simplices.

@stack 019A
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial DoldKan

noncomputable section

universe v u

namespace AlgebraicTopology.DoldKan.QInfty

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [HasFiniteLimits C] [HasFiniteColimits C] [HasImages C]
variable [HasImages (ChainComplex C ℕ)] [StrongEpiCategory C]

/-- Degreewise evaluation of the canonical `QInfty` image is canonically identified with the
categorical image of the corresponding component. -/
@[stacks 019A "canonical degenerate projector degree image comparison"]
noncomputable def evalImageIso (U : SimplicialObject C) (n : ℕ) :
    (QInfty.image U).X n ≅
      Limits.image ((HomologicalComplex.eval C (ComplexShape.down ℕ) n).map
        (QInfty : K[U] ⟶ K[U])) :=
  (PreservesImage.iso (HomologicalComplex.eval C (ComplexShape.down ℕ) n)
    (QInfty : K[U] ⟶ K[U])).symm

/-- The canonical chain-level image is identified with its degreewise image subobject. -/
@[stacks 019A "canonical degenerate projector degreewise image iso"]
noncomputable def degreeIso (U : SimplicialObject C) (n : ℕ) :
    (QInfty.image U).X n ≅ (QInfty.degreeSubobject U n : C) :=
  QInfty.evalImageIso U n ≪≫
    (Limits.imageSubobjectIso ((HomologicalComplex.eval C (ComplexShape.down ℕ) n).map
      (QInfty : K[U] ⟶ K[U]))).symm

namespace degreeIso

end degreeIso

end AlgebraicTopology.DoldKan.QInfty
