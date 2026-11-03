/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Restriction
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

/- Lemma 30.23.2 (1): for a Noetherian scheme `X` and ideal-sheaf data `I`, the
category of coherent formal modules along `I` is abelian. -/

/- Lemma 30.23.2 (2): restriction to an open subscheme gives an exact functor on
coherent formal modules. -/

/- Lemma 30.23.2 (3): exactness of a short complex of coherent formal modules can
be checked after restriction to every member of an open cover. -/

