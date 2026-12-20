/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Generator.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.AbelianDual.Functor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Evaluation into an abelian bidual

This file constructs the canonical map from a module sheaf to its double abelian dual. The
construction is explicit on every slice site: a section `x` is sent to the functional which
evaluates `q` on the restriction of `x`. It also isolates the exact separation hypothesis needed
for these evaluation maps to be monomorphisms.

As in `AbelianDual.Functor`, the coefficient sheaf may live in an independent universe, while
modules and the dual target live in a universe containing the site.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.AbelianDual

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasSheafify J AddCommGrpCat.{max u v z}]
variable (O : Sheaf J CommRingCat.{w})

/-- The abelian sheaf `𝒥` separates module maps when local maps into `𝒥` detect equality. -/
@[stacks 01DS "abelian dual separates module maps"]
def Separates
    (𝒥 : Sheaf J AddCommGrpCat.{max u v z}) : Prop :=
  ∀ {F G : ringedSiteModuleCategory.{u, v, max u v z, w} J O} (f g : F ⟶ G),
    (∀ (U : Cᵒᵖ) (q : LocalHom O 𝒥 G U),
      preFun O 𝒥 f U q = preFun O 𝒥 g U q) → f = g

end SheafOfModules.RingedSite.AbelianDual
