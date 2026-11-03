/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.AbelianDual.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.AbelianDual.InjectiveTarget
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FreeFlatCover.Flat
public import ReasLib.CategoryTheory.Abelian.FunctorialInjectives.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# The flat-bidual injective resolution

Fix an injective abelian sheaf `𝒥` which separates maps of module sheaves. Applying the canonical
free flat cover to the abelian dual of `M` and dualizing again gives
`J(M) = (FreeFlatCover(Mᵛ))ᵛ`.  Evaluation followed by the dual of the cover epimorphism is a
natural monomorphism `M ⟶ J(M)`, and every `J(M)` is injective.

The site may be locally small in independent object and morphism universes. The construction is
performed in the common universe `max u v w`; existence of extension from each slice is retained
as the exact categorical hypothesis needed by the canonical free flat cover.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.AbelianDual.Resolution

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{max u v w} RingCat.{max u v w})]
variable [HasSheafify J AddCommGrpCat.{max u v w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v w}]
variable (O : Sheaf J CommRingCat.{max u v w})
variable [SheafOfModules.Localization.HasLowerShriek.{max u v w} (ringSheaf J O)]
variable (𝒥 : Sheaf J AddCommGrpCat.{max u v w})

variable [J.HasSheafCompose
  (forget₂ RingCat.{max u v w} AddCommGrpCat.{max u v w})]
variable [Injective 𝒥]

end SheafOfModules.RingedSite.AbelianDual.Resolution
