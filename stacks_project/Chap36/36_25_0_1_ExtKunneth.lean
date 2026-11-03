/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.InternalHom

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open CategoryTheory.Functor.LaxMonoidal.InternalHom
open scoped RingedSpace.Hom RingedSpaceDerivedPullback RingedSpaceDerivedPushforward

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace ModuleDerived
namespace Kunneth

variable {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)

/- The canonical Ext Künneth morphism
`R(a)_* RHom(K, K') ⊗ R(b)_* RHom(M, M') ⟶
  R(f)_* RHom(K ⊠ M, K' ⊠ M')`, where `f = pullback.fst a b ≫ a`. -/
variable (K K' : RingedSpace.ModuleDerived X.toRingedSpace)
variable (M M' : RingedSpace.ModuleDerived Y.toRingedSpace)

/- The Ext Künneth morphism is the derived Künneth map followed by the pullback and
tensor comparisons for internal Homs. -/

end Kunneth
end ModuleDerived
end Scheme
end AlgebraicGeometry

end
