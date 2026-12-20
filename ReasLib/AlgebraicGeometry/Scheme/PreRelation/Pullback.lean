/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Pullback of relations on schemes

This module defines base change of pre-relations and relations in the slice category of schemes.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace PreRelation

/-- Pull a pre-relation on `U` back along a morphism `g : U' ⟶ U` over the base. -/
def pullback {S : Scheme.{u}} {U U' : Over S} (P : PreRelation U) (g : U' ⟶ U) :
    PreRelation U' :=
  (Over.pullback (prod.map g g)).obj P

namespace IsPreEquivalence

end IsPreEquivalence

end PreRelation

namespace Relation

/-- Pull a relation on `U` back along a morphism `g : U' ⟶ U` over the base. -/
def pullback {S : Scheme.{u}} {U U' : Over S} (Q : Relation U) (g : U' ⟶ U) :
    Relation U' :=
  (MonoOver.pullback (prod.map g g)).obj Q

end Relation

end AlgebraicGeometry.Scheme
