/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Map.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Pullback.Composition

/-!
# Étale restriction of conormal algebras

The canonical flat-base-change map identifies the conormal algebra of an
immersion with that of its pullback to an étale scheme chart, compatibly with
homogeneous components and morphisms of charts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra

variable {S : Scheme.{u}}

variable {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]
variable {U : Over S} (φ : ofOver U ⟶ X) [Etale φ]

end AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra
