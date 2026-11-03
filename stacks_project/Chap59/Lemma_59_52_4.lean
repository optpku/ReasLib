/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage.ComplexInverseSystem
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
universe u

/- Lemma 59.52.4: for the directed affine-transition system of qcqs morphisms with
both limiting cones, the canonical upper-tail colimit comparison for the pullbacks
of a cohomologically bounded-below complex is an isomorphism in every integer degree. -/

