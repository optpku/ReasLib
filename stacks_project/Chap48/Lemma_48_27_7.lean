/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.FieldChange

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 48.27.7
If a proper scheme over a field factors through the spectrum of another field, the chosen
proper dualizing complex and dualizing module agree with those of the factored morphism; after
a field extension, their pullbacks agree with the canonical objects of the base change.
-/

