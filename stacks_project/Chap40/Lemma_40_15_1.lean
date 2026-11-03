/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IndQuasiAffine.GlobalSections
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped AlgebraicGeometry

universe u

/- Lemma 40.15.1 (1): if `E` is realized inside an ind-quasi-affine scheme as the
intersection of a nonempty family of quasi-compact opens, then `E.toSpecΓ` is an embedding and
induces isomorphisms on all stalks. -/

/- Lemma 40.15.1 (2): the image of `E.toSpecΓ` is the intersection of a nonempty family of
quasi-compact opens in `Spec Γ(E, ⊤)`. -/

/- Lemma 40.15.1 (3): an ambient open subset of `X` contained in `E` has open image under the
canonical morphism `E.toSpecΓ`. -/

