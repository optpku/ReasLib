/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Morphism.ReducedImageClosure.Groupoid

@[expose] public section

open CategoryTheory

universe u

/-
Lemma 40.11.4: for an identity-on-objects morphism of groupoid schemes whose object scheme is
the spectrum of a perfect field, the reduced closed subscheme supported on the closure of the
arrow-map image inherits the structure of a groupoid scheme over the same base.
-/

