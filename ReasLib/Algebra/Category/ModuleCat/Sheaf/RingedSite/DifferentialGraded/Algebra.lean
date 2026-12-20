/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differential graded algebra sheaves

This leaf owns differential graded algebra objects in sheaves of modules over a commutative ring
sheaf on an arbitrary site.  It uses the canonical monoidal structure on module sheaves, while
keeping the cochain-complex differential and monoidal unit explicit rather than identifying a
differential graded algebra with an ordinary graded algebra sheaf.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

section

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {𝒪 : Sheaf J CommRingCat.{w}}

-- Local declaration justification (parser conflict): this lexical alias avoids introducing a
-- public `Mod(𝒪)` notation overlapping the established graded-module `Mod(...)` scopes; it
-- installs neither mathematical data nor typeclass instances.
local notation "ModO" => ringedSiteModuleCategory J 𝒪
-- Local declaration justification (parser conflict): this complex alias is tied to the preceding
-- ambient-module parser boundary and installs neither mathematical data nor a typeclass instance.
local notation "CpxO" => CochainComplex ModO ℤ

namespace DifferentialGradedAlgebra

/-- Scoped notation for differential graded algebra sheaves over a commutative ring sheaf. -/
scoped syntax:max "DGA(" term ")" : term

scoped macro_rules
  | `(DGA($O)) =>
    `(_root_.SheafOfModules.RingedSite.DifferentialGradedAlgebra (𝒪 := $O))

/-- The canonical coefficient-universe category of module sheaves used by differential graded
algebras and their monoidal constructions. -/
@[stacks 0FRF "ambient module category for differential graded algebras"]
abbrev moduleCategory :=
  ringedSiteModuleCategory.{u, v, w, w} J 𝒪

end DifferentialGradedAlgebra

open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra

namespace DifferentialGradedAlgebra

namespace MulHom

end MulHom

namespace Hom

end Hom

end DifferentialGradedAlgebra

end

end SheafOfModules.RingedSite
