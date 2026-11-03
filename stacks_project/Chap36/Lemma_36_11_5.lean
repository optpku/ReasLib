/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Coherent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalClosed
open DerivedCategory.TStructure

universe u

/- Lemma 36.11.5: on a locally Noetherian scheme, derived internal Hom from an object with
bounded-above coherent cohomology to an object with bounded-below coherent cohomology has
bounded-below coherent cohomology. -/

