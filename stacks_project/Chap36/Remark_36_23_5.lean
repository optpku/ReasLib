/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.SingleSheaf.CupProduct

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open RingedSpace.ModuleDerived RingedSpace.Module.Derived
open RingedSite.Hom.DerivedAdjunction
open Scheme.ModuleDerived.Kunneth

noncomputable section

universe u

namespace AlgebraicGeometry
namespace Scheme
namespace Modules
namespace Kunneth

variable (A : Type u) [CommRing A]
variable {X Y : Scheme.{u}}
variable (a : X ⟶ Spec (CommRingCat.of A)) (b : Y ⟶ Spec (CommRingCat.of A))

variable [MonoidalCategory
  (Tensor.globalSectionsDerived
    (Spec (CommRingCat.of A)).toRingedSpace)]

variable (F G : Scheme.QCoh X) (E : Scheme.QCoh Y) (i : ℤ)

/- Remark 36.23.5: let `S = Spec (CommRingCat.of A)`, let `a : X ⟶ S` and
`b : Y ⟶ S`, and let `F`, `G`, and `E` be quasicoherent modules on `X`, `X`, and
`Y`. If `ξ : (𝟙_ (DerivedCategory X.Modules))⟦-i⟧ ⟶ G[0]` represents a class in
`H^i(X, G)`, then cup product gives a commutative square from
`RΓ(X, F)[-i] ⊗ᴸ_A RΓ(Y, E)` to `RΓ(X, G ⊗ F) ⊗ᴸ_A RΓ(Y, E)` and from
`RΓ(X ×_S Y, p^*F ⊗ q^*E)[-i]` to
`RΓ(X ×_S Y, p^*(G ⊗ F) ⊗ q^*E)`. The bottom map uses the canonical
pullback of `ξ` and the degree-zero ordinary-tensor comparisons; the vertical maps are
the global Künneth maps followed by the derived-to-ordinary external-tensor comparisons. -/

end Kunneth
end Modules
end Scheme
end AlgebraicGeometry

end
