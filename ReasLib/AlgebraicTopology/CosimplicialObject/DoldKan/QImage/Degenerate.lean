/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Opposite
public import ReasLib.AlgebraicTopology.DoldKan.QInftyImage
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The canonical degenerate cochain image

This leaf transports the categorical image of the complementary Dold--Kan projector through
opposites. Objectwise image data uses only `HasImages`; the functorial and natural-transformation
layer adds `HasImageMaps`. It is independent of both the degreewise span presentation of degenerate
cochains and the normalized quotient of the resulting image inclusion.

@stack 019I
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [hI : HasImages (ChainComplex Aᵒᵖ ℕ)]

include hI

/-- The canonical degenerate cochain complex of a cosimplicial object. -/
@[stacks 019I "canonical degenerate cochain image"]
abbrev obj (U : CosimplicialObject A) : CochainComplex A ℕ :=
  (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).obj
    (Opposite.op (QInfty.image U.op))

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

end Functorial

namespace opposite

/-- The inclusion of the opposite-simplicial `QInfty` image into the alternating-face model. -/
@[stacks 019I "canonical opposite degenerate cochain inclusion"]
noncomputable def ι (U : CosimplicialObject A) :
    degenerate.obj U ⟶ alternatingCoface.opposite.complex.obj U :=
  (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((QInfty.toImage U.op).op)

/-- The projection from the opposite-simplicial alternating-face model to the `QInfty` image. -/
@[stacks 019I "canonical opposite degenerate cochain projection"]
noncomputable def ρ (U : CosimplicialObject A) :
    alternatingCoface.opposite.complex.obj U ⟶ degenerate.obj U :=
  (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((QInfty.fromImage U.op).op)

end opposite

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

namespace ι

end ι

namespace ρ

end ρ

end Functorial

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

end Functorial

end CategoryTheory.CosimplicialObject.DoldKan.degenerate
