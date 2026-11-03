/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FlatOver.Flattening.Representation
import StacksCheckRecall

/-!
# Universal flattening under finite presentation, purity, and properness

The ordinary universal flattening exists for finitely presented relatively pure
modules, relatively pure spaces, and the corresponding proper cases. In the first
three cases its canonical morphism is a monomorphism of finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 77.11.8: universal flattening for finitely presented relatively pure modules
and spaces, and for proper finitely presented morphisms. -/

