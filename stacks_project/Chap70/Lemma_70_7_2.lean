/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Limit.FinitePresentation
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 70.7.2 (1): finitely presented modules on the limit of a directed affine
inverse system of quasi-compact, quasi-separated algebraic spaces descend to a
finitely presented module at some stage. -/

/- Lemma 70.7.2 (2): a morphism between the limit pullbacks of two finitely
presented modules over one stage descends to a morphism over some later stage. -/

/- Lemma 70.7.2 (3): two morphisms between finitely presented modules over one
stage that agree after pullback to the limit agree after pullback to some later
stage. -/

