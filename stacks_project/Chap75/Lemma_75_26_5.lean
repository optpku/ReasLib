/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward.VectorBundleLocus
import StacksCheckRecall

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

universe u

/- Lemma 75.26.5: For a proper, flat, finitely presented morphism and a finitely
presented module flat over the target, every integer degree and rank determine an
open subspace characterized by the base-changed derived pushforward being a finite
locally free module of that rank placed in that degree. -/

