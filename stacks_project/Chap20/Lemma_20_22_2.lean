/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.HigherDirectImage.Stalk
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

/- Lemma 20.22.2 (0A3E): for a spectral map of spectral spaces, the canonical map from the stalk
of `R^p f_* F` at `y` to degree-`p` cohomology on `f⁻¹(nhdsKer {y})` is an isomorphism. -/

