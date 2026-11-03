/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Neighborhood
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Stalk
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 17.12.6 (01C0): a map from a finite-type module sheaf to a coherent one which is
injective at a stalk becomes a monomorphism after restricting to some neighborhood. -/

