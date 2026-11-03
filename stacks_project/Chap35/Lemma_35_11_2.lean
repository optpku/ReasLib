/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Standard.SmallAffine.Quasicoherent
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Presheaf

universe u

/- Lemma 35.11.2: for the small affine Zariski or étale site of `S`, base-change
compatibility, quasi-coherence, descent from the full small site, and existence of a
unique compatible quasi-coherent module on `S` are equivalent. -/

