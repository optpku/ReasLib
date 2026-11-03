/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.PointMorphism
import StacksCheckRecall

open CategoryTheory Opposite
open AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}} {K L : Type u} [Field K] [IsAlgClosed K] [Field L]
  [IsAlgClosed L]
variable {s : Spec (.of K) ⟶ S} {t : Spec (.of L) ⟶ S}

/- Remark 59.29.8: the canonical `Over` representation of the commuting
triangle gives the induced point morphism, neighborhood equivalence, and
natural stalk isomorphism. -/

#check (AlgebraicGeometry.Scheme.Etale.pointHom :
    ∀ (a : Over.mk s ⟶ Over.mk t),
      Scheme.pointSmallEtale s ⟶ Scheme.pointSmallEtale t)

#check (AlgebraicGeometry.Scheme.Etale.pointPrecomp :
    ∀ (a : Over.mk s ⟶ Over.mk t),
      (Scheme.pointSmallEtale t).fiber.Elements ⥤
        (Scheme.pointSmallEtale s).fiber.Elements)

end AlgebraicGeometry.Scheme.Etale
