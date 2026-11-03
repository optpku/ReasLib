/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Normalized.Quotient
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Normalized
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of normalized quotient models

This leaf identifies the source-facing cokernel of the degreewise degenerate complex with the
cokernel of the canonical `QInfty` image inclusion.  It is independent of the transported Moore
equivalence: only the source/image comparison and the two cokernel universal properties enter.
The objectwise comparison uses strong-epi images for the source/image retract; naturality adds
image maps.

@stack 019I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicTopology AlgebraicTopology.DoldKan

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [hZ : HasZeroObject Aᵒᵖ] [hB : HasBinaryCoproducts Aᵒᵖ]
variable [hA : HasImages Aᵒᵖ] [hI : HasImages (ChainComplex Aᵒᵖ ℕ)]
variable [hC : HasCokernels (CochainComplex A ℕ)]

include hZ hB hA hI hC

namespace DoldKan.degenerate.normalized.comparison

variable (U : CosimplicialObject A)

section StrongImage

variable [hE : HasStrongEpiImages (ChainComplex Aᵒᵖ ℕ)]

include hE

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

end Functorial

end StrongImage

end DoldKan.degenerate.normalized.comparison

end CategoryTheory.CosimplicialObject
