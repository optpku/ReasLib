/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation.Over.StalkGluing.FiniteFamily
import StacksCheckRecall

open CategoryTheory
open CategoryTheory.ObjectProperty
open AlgebraicGeometry

universe u

/- Lemma 32.20.5: for a nonempty finite family of pairwise distinct closed points whose open
complement is quasi-compact, finite-presentation schemes over the scheme are equivalent to
compatible finite-presentation schemes over the complement and the local schemes, compared over
their punctured stalk opens. -/

