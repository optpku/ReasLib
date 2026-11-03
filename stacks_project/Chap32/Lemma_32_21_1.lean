/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.IsoOverOpen.PuncturedStalk
import StacksCheckRecall

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 32.21.1: let `S` be a scheme and let `s ∈ S` be a closed point. Let `U` satisfy
`(U : Set S) = ({s} : Set S)ᶜ`, with `U.ι` quasi-compact, and let `V` be the complement of the
closed point in `Spec(𝒪_{S,s})`. Base change along `S.fromSpecStalk s` is an equivalence between
finite-presentation morphisms that are isomorphisms over `U` and those that are isomorphisms over
`V`. -/

