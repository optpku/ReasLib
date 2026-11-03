/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.Graph
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Hilbert.Numerical

/-!
# Numerical loci of relative morphisms

The numerical relative-Hom functor `Mor^P_B(Y, X)` is the preimage of
`Hilb^P_{Y ×_B X/B}` along the graph comparison `Mor_B(Y, X) ⟶ Hilb_{Y ×_B X/B}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

variable {S : Scheme.{u}} {Y B X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
