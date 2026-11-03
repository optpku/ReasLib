/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.PseudoCoherent.HomotopyColimit.Support

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

/- Lemma 75.18.2: on a quasi-compact quasi-separated scheme, a derived module supported
on a closed subset with quasi-compact complement is pseudo-coherent exactly when it has a
sequential homotopy-colimit presentation by perfect objects supported on that subset whose
canonical maps become isomorphisms after successively lower truncations. -/

