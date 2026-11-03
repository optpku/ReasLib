/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.HomOfCocontinuous
public import ReasLib.AlgebraicGeometry.RingedSite.Module.LowerShriek

/-!
# Canonical restrictions of ringed topoi

Continuous and cocontinuous site functors induce ringed-topos morphisms with the
restricted structure sheaf. An object-surjective family of these restrictions
detects flatness.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v uX vX uY vY uI w

namespace RingedSite.Cocontinuous

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) 

variable [HasSheafify J (Type w)]

variable [J.HasSheafCompose (forget RingCat.{w})]

end RingedSite.Cocontinuous

namespace RingedSite.ToposHom

end RingedSite.ToposHom
