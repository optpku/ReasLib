/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Over.StalkGluing
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

/- Lemma 32.20.1: let `S` be a scheme and `s` a closed point whose open complement `U` is
quasi-compact. Finite-presentation schemes over `S` are equivalent to compatible
finite-presentation schemes over `U` and over `Spec(𝒪_{S,s})`, identified over the punctured local
scheme. -/

