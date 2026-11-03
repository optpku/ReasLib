/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FormallyUnramified.EtaleLocal
import StacksCheckRecall

/-!
# Étale scheme-square characterizations of formal unramifiedness

A morphism of algebraic spaces is formally unramified if and only if every
commutative square with étale vertical arrows from schemes has formally
unramified top arrow in the sense of Definition 37.6.1, and if and only if
some such square with surjective vertical arrows does.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FormallyUnramified

/- Lemma 76.14.2 (1): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Then `f` is formally unramified if and only if, for
every commutative square with étale vertical arrows from schemes, the top
arrow is formally unramified as a morphism of schemes in the sense of
Definition 37.6.1. -/

/- Lemma 76.14.2 (2): Let `S` be a scheme. Let `f : X ⟶ Y` be a morphism of
algebraic spaces over `S`. Then `f` is formally unramified if and only if there
is a commutative square with étale surjective vertical arrows from schemes
whose top arrow is formally unramified as a morphism of schemes in the sense
of Definition 37.6.1. -/

/- A formally unramified morphism of algebraic spaces has formally unramified
top arrow on every commutative square with étale vertical arrows from schemes. -/

/- A morphism of algebraic spaces is formally unramified as soon as some
commutative square with étale surjective vertical arrows from schemes has
formally unramified top arrow. -/

/- On a commutative square with étale surjective vertical arrows from schemes,
space-level formal unramifiedness of the bottom arrow is equivalent to
scheme-level formal unramifiedness of the top arrow. -/

end AlgebraicGeometry.AlgebraicSpace.FormallyUnramified
