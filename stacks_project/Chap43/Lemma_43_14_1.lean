/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Coherent.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Tor.Coherent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure
open scoped RingedTensor

universe u

/- Lemma 43.14.1 (1): on a locally Noetherian scheme, every Tor sheaf of two
coherent `𝒪_X`-modules is coherent. -/

/- Lemma 43.14.1 (2): on a locally Noetherian scheme, the derived tensor product
of two bounded-above complexes with coherent cohomology is again bounded above
with coherent cohomology. -/

