/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Descent.Fpqc
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Galois.Basic
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Category.Cat.Terminal
public import Mathlib.CategoryTheory.SingleObj

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Bicategory Pseudofunctor.StrongTrans

noncomputable section

universe u v

namespace AlgebraicGeometry

namespace FieldExtension.Galois

end FieldExtension.Galois

namespace Scheme.QCoh.Galois

/-- A specified object of the chosen terminal category in `Cat`. -/
noncomputable def terminalPoint : (⊤_ Cat.{v, u}) :=
  (Limits.terminalIsTerminal.from
    (Cat.of (ShrinkHoms.{u} PUnit.{u + 1}) : Cat.{v, u})).toFunctor.obj
      (ShrinkHoms.toShrinkHoms PUnit.unit)

/-- The morphism in the locally discrete one-object category corresponding to a
Galois element. -/
def index
    (k K : Type u) [Field k] [Field K] [Algebra k K] (σ : Gal(K/k)) :
    (LocallyDiscrete.mk (SingleObj.star (Gal(K/k))) ⟶
      LocallyDiscrete.mk (SingleObj.star (Gal(K/k)))) :=
  (SingleObj.toEnd (Gal(K/k)) σ).asHom.toLoc

namespace DescentData

end DescentData

namespace restriction

end restriction

end Scheme.QCoh.Galois

end AlgebraicGeometry
