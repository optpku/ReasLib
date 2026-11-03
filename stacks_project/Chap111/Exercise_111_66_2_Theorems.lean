/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Representability
public import ReasLib.AlgebraicGeometry.Scheme.BigZariski.Representability
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.TheoremOfCube
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Curve.Representability
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Torsion
public import ReasLib.Topology.Sober.GenericPoint
import StacksCheckRecall

@[expose] public section

universe u w

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry

section

variable (X : Scheme.{u})

/- Exercise 111.66.2 (Theorems) (1): a scheme is T0 and QuasiSober, so every
irreducible closed subset of its underlying space has a unique generic point. -/

/- Exercise 111.66.2 (Theorems) (2): a Zariski sheaf of types on schemes is
representable if it is covered by a jointly surjective family of relatively
representable open immersions from representable functors. -/

/- Exercise 111.66.2 (Theorems) (3): the relative Picard functor of a smooth
projective curve over a separably closed field is representable; this includes
the algebraically closed case, since IsAlgClosed implies IsSepClosed. -/

/- Exercise 111.66.2 (Theorems) (4): if `1 ≤ n` is invertible in an algebraically
closed field `k`, the `n`-torsion in the Picard group of a smooth projective
curve `X` is additively equivalent to `2 * genus X` copies of `ZMod n`. -/

/- Exercise 111.66.2 (Theorems) (5): theorem of the cube: an invertible module on
`X ×[S] Y ×[S] Z` is trivial if its two section-face restrictions and one
`Z`-fibre restriction are trivial. This specializes to a triple product of
smooth projective varieties over an algebraically closed field with k-points. -/

end
