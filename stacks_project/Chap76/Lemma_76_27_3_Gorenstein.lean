/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Gorenstein
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Gorenstein.Global

/-!
# Gorenstein algebraic spaces and morphisms

The source spelling of pointwise Gorensteinness is retained as a transparent
abbreviation for the canonical predicate.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty
open Scheme.Germ.MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

#check (AlgebraicGeometry.AlgebraicSpace.IsGorenstein :
  {S : Scheme.{u}} → AlgebraicSpace S → Prop)

#check (AlgebraicGeometry.AlgebraicSpace.IsGorenstein.spec :
  ∀ {S : Scheme.{u}} (X : AlgebraicSpace S) [IsGorenstein X],
    existsSurjectiveEtale (Scheme.Gorenstein : ObjectProperty Scheme.{u}) X)

#check (AlgebraicGeometry.AlgebraicSpace.IsGorenstein.of :
  ∀ {S : Scheme.{u}} {X : AlgebraicSpace S}
    (h : existsSurjectiveEtale (Scheme.Gorenstein : ObjectProperty Scheme.{u}) X),
    IsGorenstein X)

end AlgebraicGeometry.AlgebraicSpace
