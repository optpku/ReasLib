/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.WithSection.IsoClasses

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/- Lemma 99.11.7 (1): universal preservation of the structure sheaf makes the
section-rigidified Picard projection fibred in setoids. -/

/- Lemma 99.11.7 (2): fibre isomorphism classes are the coproduct over maps
from the test scheme of the kernels of section pullback on Picard groups. -/

