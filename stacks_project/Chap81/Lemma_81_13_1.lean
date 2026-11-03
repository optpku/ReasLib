/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.KernelPairCoequalizer
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.KernelPairCoequalizer

universe u

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/- Lemma 81.13.1
The kernel pair of a proper morphism with locally Noetherian target has a
coequalizer among all algebraic spaces over the arbitrary base scheme `S`.
-/

