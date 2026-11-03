/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Germ.MorphismProperties
public import ReasLib.AlgebraicGeometry.Scheme.Germ.Morphism.Etale

@[expose] public section

open CategoryTheory

universe u

/- Definition 35.20.2: a morphism of scheme germs is étale (respectively smooth) if it
has an étale (respectively smooth) representative on an open neighborhood of the
distinguished source point. -/

