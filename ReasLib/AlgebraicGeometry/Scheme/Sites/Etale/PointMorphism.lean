/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Sites.Point.Category

/-!
# Morphisms of geometric points on the small étale site

A morphism of geometric points over a scheme induces a morphism of the
corresponding site points. On étale neighborhoods, the induced functor
takes a lift of the target point to a lift of the source point by
precomposition.
-/

open CategoryTheory Opposite
open AlgebraicGeometry

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}} {K L : Type u} [Field K] [IsAlgClosed K] [Field L]
  [IsAlgClosed L]
variable {s : Spec (.of K) ⟶ S} {t : Spec (.of L) ⟶ S}

/-- The morphism of small-étale site points induced by a morphism of geometric
points represented by an `Over` morphism. -/
noncomputable def pointHom (a : Over.mk s ⟶ Over.mk t) :
    Scheme.pointSmallEtale s ⟶ Scheme.pointSmallEtale t :=
  GrothendieckTopology.Point.Hom.mk
    (Functor.whiskerLeft (Etale.forget S) (coyoneda.map a.op))

/-- The neighborhood functor induced by precomposition with a geometric-point
morphism. -/
noncomputable def pointPrecomp (a : Over.mk s ⟶ Over.mk t) :
    (Scheme.pointSmallEtale t).fiber.Elements ⥤
      (Scheme.pointSmallEtale s).fiber.Elements :=
  NatTrans.mapElements (pointHom a).hom

end AlgebraicGeometry.Scheme.Etale
