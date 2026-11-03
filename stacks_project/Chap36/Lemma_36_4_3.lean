/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.GlobalSections.Acyclic

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 36.4.3: on a quasi-compact and quasi-separated scheme, applying global
sections to a complex of quasi-coherent modules whose terms are right-acyclic for
global sections computes its unbounded derived global sections. -/

