/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0B8S

# The additive exact sequence of a kernel ideal

A locally surjective morphism of sheaves of commutative rings has an underlying short exact
sequence of additive sheaves.  This site-level leaf owns that sequence independently of any
cohomology theory or square-zero hypothesis.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

namespace KernelIdeal

variable {A Q : Sheaf J CommRingCat.{w}} (π : A ⟶ Q)

/-- The kernel ideal of `π`, viewed as an additive sheaf. -/
abbrev underlyingAdditive : Sheaf J AddCommGrpCat.{w} :=
  (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).obj (sheaf π)

/-- The unit `A`-module viewed as an additive sheaf. -/
abbrev underlyingUnit (A : Sheaf J CommRingCat.{w}) : Sheaf J AddCommGrpCat.{w} :=
  (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).obj (unitModule J A)

/-- The target term of the kernel sequence after restricting scalars to `A` and forgetting the
module structure. -/
abbrev underlyingTarget : Sheaf J AddCommGrpCat.{w} :=
  (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).obj
    ((SheafOfModules.pushforward (ringedSiteStructureMap π)).obj (unitModule J Q))

/-- The inclusion of the kernel ideal after forgetting to additive sheaves. -/
abbrev underlyingInclusion :
    underlyingAdditive π ⟶ underlyingUnit A :=
  (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).map (ι π)

/-- The underlying additive map of a morphism of commutative-ring sheaves. -/
abbrev underlyingProjection :
    underlyingUnit A ⟶ underlyingTarget π :=
  (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).map (map π)

end KernelIdeal

end SheafOfModules.RingedSite
