/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap67.Definition_67_48_3_Normalization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.UniversalProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Normalization.SteinFactorization
import StacksCheckRecall

/-!
# Stein factorization for universally closed quasi-separated morphisms

A universally closed quasi-separated morphism of algebraic spaces factors
through the relative normalization of the target in the source. The first
factor is universally closed, quasi-compact, quasi-separated and surjective,
the second factor is integral, the first factor pushes the structure sheaf
isomorphically onto the intermediate structure sheaf, and the intermediate
space is the relative spectrum of the pushed-forward structure sheaf.
Formation of this factorization commutes with flat base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 76.36.1 (1): the morphism to the relative normalization is universally
closed. -/

/- Lemma 76.36.1 (2): the morphism to the relative normalization is
quasi-compact. -/

/- Lemma 76.36.1 (3): the morphism to the relative normalization is
quasi-separated. -/

/- Lemma 76.36.1 (4): the morphism to the relative normalization is
surjective. -/

/- Lemma 76.36.1 (5): the structure morphism from the relative normalization is
integral. -/

/- Lemma 76.36.1 (6): the structure-sheaf map of the morphism to the relative
normalization is an isomorphism. -/

/- Lemma 76.36.1 (7): the relative normalization is uniquely isomorphic over the
target to Spec_Y of the pushed-forward structure sheaf. -/

/- Lemma 76.36.1 (8): the intermediate space is the normalization of the target
in the source. -/

/- Lemma 76.36.1 (9): the constructed factorization is a relative-normalization
factorization. -/

/- Lemma 76.36.1 (10): the canonical maps through the relative normalization factor
the original morphism. -/

/- Lemma 76.36.1 (11): formation of the factorization commutes with flat base change. -/

end AlgebraicGeometry.AlgebraicSpace
