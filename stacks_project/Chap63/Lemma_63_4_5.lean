/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Properties
public import stacks_project.Chap59.Proposition_59_55_2_Over
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint AlgebraicGeometry.Scheme.Etale

universe u

/- Lemma 63.4.5. Compact-support direct image along a locally quasi-finite
morphism has stalks naturally isomorphic to the coproduct of the stalks over
same-field geometric lifts, is exact, and commutes with direct sums. -/

