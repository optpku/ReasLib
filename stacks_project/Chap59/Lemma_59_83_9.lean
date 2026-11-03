/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Curve.LocallyConstantExtensionByZero
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme
open CategoryTheory.Sheaf

universe u

/- Lemma 59.83.9. On a reduced separated finite-type scheme of dimension at most
one over an algebraically closed field, extension by zero from a connected open
subscheme of a finite locally constant sheaf of prime-field vector spaces satisfies
statements (1)–(8). -/

