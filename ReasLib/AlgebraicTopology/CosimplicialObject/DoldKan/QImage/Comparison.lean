/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.Degenerate
public import ReasLib.AlgebraicTopology.CosimplicialObject.DoldKan.QImage.Degenerate
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison of the source and projector-image degenerate complexes

This is the assumption-layer bridge between the source-facing degreewise degenerate complex and
the canonical image of the complementary Dold--Kan projector.  Objectwise maps use only the
image data needed by the two constructions; retract laws add strong-epi images, and naturality
adds image maps.  The decomposition leaves consume this bridge but do not own it.

@stack 019I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

universe u v

namespace CategoryTheory.CosimplicialObject

variable {A : Type u} [Category.{v} A] [Preadditive A]
variable [hZ : HasZeroObject Aᵒᵖ] [hB : HasBinaryCoproducts Aᵒᵖ]
variable [hA : HasImages Aᵒᵖ] [hI : HasImages (ChainComplex Aᵒᵖ ℕ)]

include hZ hB hA hI

namespace DoldKan.degenerate.comparison

variable {U V : CosimplicialObject A}

section StrongImage

variable [hE : HasStrongEpiImages (ChainComplex Aᵒᵖ ℕ)]

include hE

end StrongImage

section Functorial

variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hM

namespace hom

end hom

namespace inv

end inv

end Functorial

section NaturalIso

variable [hE : HasStrongEpiImages (ChainComplex Aᵒᵖ ℕ)]
variable [hM : HasImageMaps (ChainComplex Aᵒᵖ ℕ)]

include hE hM

end NaturalIso

end DoldKan.degenerate.comparison

end CategoryTheory.CosimplicialObject
