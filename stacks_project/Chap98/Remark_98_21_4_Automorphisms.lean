/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalHom
import StacksCheckRecall

/-!
# Automorphisms of lifts along a first-order thickening

Infinitesimal automorphisms act on morphisms of lifts. The canonical
identifications with the infinitesimal module identify the two operations,
giving a simply transitive action whenever the Hom-set is nonempty.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupoidsOver

universe u

/- Remark 98.21.4 (Automorphisms). The canonical infinitesimal module acts
simply transitively on every nonempty Hom-set of lifts. -/

