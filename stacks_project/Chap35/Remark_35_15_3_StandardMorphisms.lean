/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AffineScheme.StandardMorphisms

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.AffineScheme

#check (AlgebraicGeometry.AffineScheme.standardSmooth :
  MorphismProperty AffineScheme.{u})

#check (AlgebraicGeometry.AffineScheme.standardSyntomic :
  MorphismProperty AffineScheme.{u})

#check (AlgebraicGeometry.AffineScheme.standardEtale :
  MorphismProperty AffineScheme.{u})

end AlgebraicGeometry.AffineScheme
