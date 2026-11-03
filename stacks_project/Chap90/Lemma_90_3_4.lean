/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.FormalDeformation.Length
public import ReasLib.RingTheory.LocalRing.Length.ResidueImage

/-!
# Length of a module over a local `Λ`-algebra

For a local `Λ`-algebra with residue field `k`, length over `Λ` differs from length
over `A` by the finite degree of `k` over `residueImage Λ k`. In the classical case the
degree is `1`.
-/

@[expose] public section

open Algebra
open IsLocalRing

universe u v w

/- Lemma 90.3.4 (1): if `A` is a local `Λ`-algebra with residue field identified with `k`,
then restriction of scalars multiplies module length by `[k : residueImage Λ k]`. -/

/- Lemma 90.3.4 (2): in the classical case, module length over `A` equals module length
over `Λ`. -/

