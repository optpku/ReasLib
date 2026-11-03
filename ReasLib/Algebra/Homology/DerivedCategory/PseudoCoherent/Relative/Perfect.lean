/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent.Relative.Basic
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Relative
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative perfect objects

An `R`-perfect object of the derived category of `A`-modules is pseudo-coherent over `A` and has
finite Tor dimension after restriction of scalars to `R`.  The predicate is defined for every
commutative `R`-algebra; flatness and finite presentation are hypotheses of the geometric results
that use it, not part of the intrinsic predicate.

@stack 0DHS
@stack 0DHT
-/

@[expose] public section

noncomputable section

open CategoryTheory
open ComplexShape

universe u

namespace CategoryTheory.DerivedCategory

/- Proof strategy: unfold `IsPerfectOver` and `perfectOver`; membership in the defining
intersection is exactly the displayed conjunction. -/

/- Proof strategy: rewrite `hK` with `isPerfectOver_iff` and take its pseudo-coherent
component. -/

/- Proof strategy: rewrite `hK` with `isPerfectOver_iff` and take its finite-Tor-dimension
component. -/

/- Proof strategy: use `isPerfectOver_iff` and combine retract stability of
`DerivedCategory.IsPseudoCoherent` with retract stability of
`HasFiniteTorDimensionOver R`; restriction of scalars preserves the retract diagram. -/

/- Proof strategy: split with `isPerfectOver_iff`, transport pseudo-coherence and finite Tor
dimension along `e`, and reassemble the two components. -/

/- Proof strategy: express `perfectOver` as the intersection of pseudo-coherence and finite Tor
dimension after exact restriction of scalars, then combine the existing triangulated-object-property
instances for those two predicates. -/

end CategoryTheory.DerivedCategory

end
