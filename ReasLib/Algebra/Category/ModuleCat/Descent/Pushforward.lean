/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Pushforward of module descent data

For a homomorphism of commutative rings, `ModuleCat.descentPushforward`
is the right adjoint to the comparison functor from modules over the source
ring to coalgebras for the extension–restriction of scalars comonad.

The module constructs the equalizer of the restricted coaction and the unit
of the scalar extension adjunction. It supplies the limit property of this
equalizer fork and constructs its image under extension of scalars.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

namespace ModuleCat

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The descent pushforward along a ring homomorphism, realized as the right adjoint
to the comonad comparison functor for extension and restriction of scalars. -/
noncomputable def descentPushforward (f : R →+* S) :
    (extendRestrictScalarsAdj.{w} f).toComonad.Coalgebra ⥤ ModuleCat.{max w v} R :=
  Comonad.ComonadicityInternal.rightAdjointComparison (extendRestrictScalarsAdj.{w} f)

end ModuleCat

namespace ModuleCat.DescentPushforward

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- The equalizer fork of a descent coaction and the adjunction unit. -/
noncomputable def fork (f : R →+* S)
    (D : (ModuleCat.extendRestrictScalarsAdj.{w} f).toComonad.Coalgebra) :
    Fork ((ModuleCat.restrictScalars f).map D.a)
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app
        ((ModuleCat.restrictScalars f).obj D.A)) :=
  Fork.ofι
    (equalizer.ι ((ModuleCat.restrictScalars f).map D.a)
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app
        ((ModuleCat.restrictScalars f).obj D.A)))
    (equalizer.condition ((ModuleCat.restrictScalars f).map D.a)
      ((ModuleCat.extendRestrictScalarsAdj f).unit.app
        ((ModuleCat.restrictScalars f).obj D.A)))

/-- The scalar-extension image of the equalizer fork associated to a descent coaction. -/
noncomputable def baseChangeFork (f : R →+* S)
    (D : (ModuleCat.extendRestrictScalarsAdj.{w} f).toComonad.Coalgebra) :
    Fork ((ModuleCat.extendScalars f).map ((ModuleCat.restrictScalars f).map D.a))
      ((ModuleCat.extendScalars f).map
        ((ModuleCat.extendRestrictScalarsAdj f).unit.app
          ((ModuleCat.restrictScalars f).obj D.A))) :=
  Fork.ofCone ((ModuleCat.extendScalars f).mapCone (fork f D))

/-- The equalizer fork of a descent coaction and the adjunction unit is limiting. -/
noncomputable def forkIsLimit (f : R →+* S)
    (D : (ModuleCat.extendRestrictScalarsAdj.{w} f).toComonad.Coalgebra) :
    IsLimit (fork f D) :=
  equalizerIsEqualizer ((ModuleCat.restrictScalars f).map D.a)
    ((ModuleCat.extendRestrictScalarsAdj f).unit.app
      ((ModuleCat.restrictScalars f).obj D.A))

end ModuleCat.DescentPushforward
