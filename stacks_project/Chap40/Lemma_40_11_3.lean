/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Morphism.ReducedImageClosure

@[expose] public section

open CategoryTheory

universe u

/- Lemma 40.11.3: for an identity-on-objects morphism of groupoid schemes, the target
composition maps the fibre product of the reduced closure of the arrow-map image
set-theoretically into that reduced closure. -/

