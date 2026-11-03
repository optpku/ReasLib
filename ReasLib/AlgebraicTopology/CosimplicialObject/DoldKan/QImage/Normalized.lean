/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Degenerate
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The canonical normalized image quotient

This leaf forms the cokernel of the canonical `QInfty` image inclusion and exposes its universal
descent API. Objectwise quotient data uses only chain images and cochain cokernels; functorial
naturality adds image maps. It does not include the separate split-retract consequences of the image
model.

@stack 019I
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicTopology
open AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [hI : HasImages (ChainComplex Aᵒᵖ ℕ)] [hC : HasCokernels (CochainComplex A ℕ)]

include hI hC

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

end Functorial

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

end Functorial

section Split

variable [hE : HasStrongEpiImages (ChainComplex Aᵒᵖ ℕ)]

include hE

namespace ι

end ι

namespace π

end π

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

namespace ι

end ι

namespace π

end π

end Functorial

end Split

end CategoryTheory.CosimplicialObject.DoldKan.degenerate.normalized
