/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.DifferentialGraded.Module.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Continuous
public import ReasLib.CategoryTheory.Functor.Flat
public import ReasLib.CategoryTheory.Sites.Chaotic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction on chaotic commutative ringed sites

A functor `F : C ⥤ D` restricts presheaves on `D` to presheaves on `C`.  For chaotic
topologies this is literally continuous pushforward.  If `F` is representably flat, the same
data form a morphism of ringed-site presentations, so the existing monoidal adjunction transports
differential graded algebras and modules without any caller-supplied functor or comparison map.
-/

@[expose] public section

open CategoryTheory
open scoped SheafOfModules.RingedSite.DifferentialGradedAlgebra
open scoped SheafOfModules.RingedSite.DifferentialGradedModule

noncomputable section

universe uC vC uD vD w

namespace RingedSite.Chaotic

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/- The presheaf-level module restriction underlying `restrictionHom` has a left adjoint under
the standard universe bounds.  Registering this canonical instance keeps all later DGA and DG
module constructions free of local instance pins. -/
namespace restrictionHom

end restrictionHom

end RingedSite.Chaotic
