/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification.ComponentFactorization

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 54.7.3: in the non-isomorphism case of Situation 54.7.1, some nonzero
element of the maximal ideal of `A` has, at a closed point belonging only to each
chosen irreducible component of the closed fibre, a factorization whose first factor
lies in the stalk maximal ideal and remains nonzero in the reduced component stalk. -/

