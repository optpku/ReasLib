/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.CanonicalAutomorphism
public import stacks_project.Chap98.Remark_98_21_9_Canonical_automorphism_Kaehler
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry Functor
open AlgebraicGeometry.GroupoidsOver

universe u

/- Remark 98.21.9 (Canonical automorphism)
For a fibre morphism over Spec(B) between objects descending from Spec(A),
the difference of its pullbacks along b ↦ (b, d b) and b ↦ (b, 0) is an
infinitesimal automorphism with values in the Kähler differential module.
-/

