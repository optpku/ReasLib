/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.Direct
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.OfHomQuasiInverse
import Mathlib.Tactic.CrossRefAttribute

/-!
# Components of inverse-image morphism comparisons

This leaf exposes the forward and inverse components of the comparison and choice-independence
isomorphisms for both explicit presentations of inverse image on stack-morphism categories.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage

variable {u : C ⥤ D}

section Direct

variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

namespace mapHom.comparisonIso.hom

end mapHom.comparisonIso.hom

namespace mapHom.comparisonIso.inv

end mapHom.comparisonIso.inv

namespace mapHom.choiceIso.hom

end mapHom.choiceIso.hom

namespace mapHom.choiceIso.inv

end mapHom.choiceIso.inv

end Direct

section OfHomQuasiInverse

variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]
variable [u.IsContinuous J K]

namespace mapHom.ofHomQuasiInverse.comparisonIso.hom

end mapHom.ofHomQuasiInverse.comparisonIso.hom

namespace mapHom.ofHomQuasiInverse.comparisonIso.inv

end mapHom.ofHomQuasiInverse.comparisonIso.inv

namespace mapHom.ofHomQuasiInverse.choiceIso.hom

end mapHom.ofHomQuasiInverse.choiceIso.hom

namespace mapHom.ofHomQuasiInverse.choiceIso.inv

end mapHom.ofHomQuasiInverse.choiceIso.inv

end OfHomQuasiInverse

end StackOver.InverseImage

end CategoryTheory
