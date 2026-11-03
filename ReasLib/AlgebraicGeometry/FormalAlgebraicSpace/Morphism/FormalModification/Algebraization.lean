/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalSpectrum.Adic
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Morphism.FormalModification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CompletionAlongSubspace.BaseChange

/-!
# Algebraization of formal modifications after adic formal-spectrum tests

A formal modification of locally Noetherian formal algebraic spaces algebraizes
after an adic test from an adic Noetherian ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FormalAlgebraicSpace
  AlgebraicGeometry.AlgebraicSpace AlgebraicGeometry.AffineFormalAlgebraicSpace
  CategoryTheory.Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

end AlgebraicGeometry.FormalAlgebraicSpace
