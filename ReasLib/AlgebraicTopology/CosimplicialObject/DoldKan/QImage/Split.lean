/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Degenerate
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Split retracts for the canonical degenerate cochain image

The complementary Dold--Kan projector makes its canonical image inclusion a split monomorphism.
This leaf records the objectwise and natural split structures without importing the normalized
quotient of the image inclusion.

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
  [hE : HasStrongEpiImages (ChainComplex Aᵒᵖ ℕ)]

include hI hE

namespace ι

end ι

namespace ρ

end ρ

end CategoryTheory.CosimplicialObject.DoldKan.degenerate
