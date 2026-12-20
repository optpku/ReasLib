/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import ReasLib.CategoryTheory.Adjunction.HomologicalComplex
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FlatMorphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Tactic.CrossRefAttribute

/-! 
# K-injective direct images of modules

The flat-pullback/exact-adjunction API gives the ringed-space specialization of the generic
K-injective transport theorem.  The construction is an instance so later derived pushforward
arguments do not rebuild the same adjunction and exactness witnesses.
-/

@[expose] public section

open CategoryTheory ComplexShape AlgebraicGeometry
open AlgebraicGeometry.RingedSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.KInjective

variable {X Y : RingedSpace.{u}}

/-- The termwise cochain-complex direct image attached to a ringed-space morphism. -/
abbrev complex (f : X ⟶ Y) :
    CochainComplex X.Modules ℤ ⥤ CochainComplex Y.Modules ℤ :=
  letI : (f _*).Additive := ⟨by intros; rfl⟩
  (f _*).mapHomologicalComplex (up ℤ)

section

-- The target unfolds through several sheaf functors.  Keep the extra elaboration budget local
-- to the canonical instance instead of making it part of the importing environment.
set_option maxHeartbeats 800000

end

end AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.KInjective

end
