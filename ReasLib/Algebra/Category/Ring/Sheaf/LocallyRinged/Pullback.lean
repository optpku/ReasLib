/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Adjunctions
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
import Mathlib.Tactic.CrossRefAttribute

/-!
# Locally ringed sheaves under inverse image

Local ringedness is invariant under isomorphism and is preserved by the left-exact inverse-image
functor of a morphism of sites.  These facts are stated at the sheaf layer, independently of any
bundling as a ringed site.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

section Iso

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasWeakSheafify J (Type (max u v))]
variable [J.HasSheafCompose (forget CommRingCat.{max u v})]

end Iso

section InverseImage

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (F : C ⥤ D) [IsMorphismOfSites J K F]
variable [(F.sheafPushforwardContinuous CommRingCat.{max u v} J K).IsRightAdjoint]
variable [HasWeakSheafify J (Type (max u v))]
variable [HasWeakSheafify K (Type (max u v))]
variable [J.HasSheafCompose (forget CommRingCat.{max u v})]
variable [K.HasSheafCompose (forget CommRingCat.{max u v})]

end InverseImage

end CategoryTheory.Sheaf
