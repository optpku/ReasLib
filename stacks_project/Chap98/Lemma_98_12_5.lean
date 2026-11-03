/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt.ResidueExtension
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupoidsOver
open scoped BasedFunctor

universe u

/- Lemma 98.12.5
A finite residue-field extension preserves smoothness of the predeformation
functor induced by an object versal at a finite type point, assuming the
Rim-Schlessinger condition.
-/

