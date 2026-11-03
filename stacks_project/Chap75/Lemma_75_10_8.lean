/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Glueing
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits

universe u

/- Lemma 75.10.8. Derived module objects with an overlap isomorphism on an
 elementary distinguished square glue to a global object with compatible
 restriction isomorphisms. For these same isomorphisms, compatible morphisms
 into restrictions of a global object extend to a global morphism. -/

