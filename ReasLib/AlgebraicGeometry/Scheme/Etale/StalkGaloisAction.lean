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
# Geometric point automorphisms on étale stalks

An automorphism over `S` of a geometric point of `S` acts on the lifts of
that point to étale `S`-schemes by precomposition. The resulting natural
transformation `geometricPointFiberMap` induces `stalkGaloisAction`, an
endomorphism of the stalk of each set-valued presheaf on the small étale site.
-/

open CategoryTheory Opposite
open AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The automorphism of a geometric point acts on pointed étale neighborhoods by
precomposing their chosen lifts with the underlying map of the automorphism. -/
noncomputable def geometricPointFiberMap
    (s : Spec (.of Ω) ⟶ S) (σ : Over.mk s ≅ Over.mk s) :
    (Scheme.pointSmallEtale s).fiber ⟶ (Scheme.pointSmallEtale s).fiber :=
  Functor.whiskerLeft (Etale.forget S) (coyoneda.map σ.hom.op)

/-- The automorphism of a geometric point induces an endomorphism of every
presheaf fiber on the small étale site. -/
noncomputable def stalkGaloisAction
    (s : Spec (.of Ω) ⟶ S) (σ : Over.mk s ≅ Over.mk s)
    (F : S.Etaleᵒᵖ ⥤ Type u) :
    (Scheme.pointSmallEtale s).presheafFiber.obj F →
      (Scheme.pointSmallEtale s).presheafFiber.obj F :=
  (GrothendieckTopology.Point.Hom.presheafFiber
    (⟨geometricPointFiberMap s σ⟩ :
      Scheme.pointSmallEtale s ⟶ Scheme.pointSmallEtale s)).app F

end AlgebraicGeometry.Scheme.Etale
