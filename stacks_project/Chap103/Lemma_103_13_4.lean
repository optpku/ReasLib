/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Affine
import StacksCheckRecall

/-!
# Quasi-coherent direct images along affine morphisms

Along an affine morphism of algebraic stacks, `f_{QCoh,*}` is exact and
preserves direct sums and all coefficient-universe-small colimits, while
`R^i f_{QCoh,*}` vanishes for every `i > 0`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits GroupoidsOver
open scoped Bicategory

noncomputable section

universe u

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

/- Lemma 103.13.4 (1): positive-degree quasi-coherent higher direct images vanish. -/

/- Lemma 103.13.4 (2): quasi-coherent direct image is exact. -/

/- Lemma 103.13.4 (3): quasi-coherent direct image preserves direct sums. -/

/- Lemma 103.13.4 (4): quasi-coherent direct image preserves all small colimits. -/

