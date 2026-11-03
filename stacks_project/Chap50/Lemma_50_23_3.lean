/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Gysin.ClosedImmersion
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory Opposite Scheme.Hom
open scoped AlgebraicGeometry

universe u

/- Lemma 50.23.3: the canonical Gysin morphism for a finitely presented closed immersion
with rank-`c` locally free conormal sheaf agrees locally with the morphism determined by any
ordered equation presentation. -/

