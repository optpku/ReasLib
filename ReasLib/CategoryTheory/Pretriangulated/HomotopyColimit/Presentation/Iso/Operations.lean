/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Iso.Definition
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Morphism.Iso.Operations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Operations on Isomorphisms of Telescope Presentations

Compatible isomorphisms of explicit telescope presentations admit identity, inverse, and
composition operations over the corresponding operations on sequential-diagram isomorphisms.
The object-isomorphism and forgetful computations are exposed for downstream rewriting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit.Presentation.Iso

open Limits.Sequential

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The identity compatible isomorphism of a telescope presentation. -/
@[stacks 0CRH]
def refl {K : ℕ ⥤ D} {X : D} (P : HomotopyColimit.Presentation K X) :
    HomotopyColimit.Presentation.Iso (CategoryTheory.Iso.refl K) P P :=
  HomotopyColimit.Presentation.HomWithIso.id P

/-- Compose compatible isomorphisms of telescope presentations. -/
@[stacks 0CRH]
def trans {K L M : ℕ ⥤ D} {e : K ≅ L} {f : L ≅ M} {X Y Z : D}
    {P : HomotopyColimit.Presentation K X} {Q : HomotopyColimit.Presentation L Y}
    {R : HomotopyColimit.Presentation M Z}
    (Φ : HomotopyColimit.Presentation.Iso e P Q)
    (Ψ : HomotopyColimit.Presentation.Iso f Q R) :
    HomotopyColimit.Presentation.Iso (e ≪≫ f) P R :=
  HomotopyColimit.Presentation.HomWithIso.comp Φ Ψ

end CategoryTheory.HomotopyColimit.Presentation.Iso
