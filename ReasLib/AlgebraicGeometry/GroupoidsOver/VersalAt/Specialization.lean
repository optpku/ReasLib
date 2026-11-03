/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.AlgebraicGeometry.GroupoidsOver.LimitPreserving
public import ReasLib.AlgebraicGeometry.GroupoidsOver.StrongRimSchlessinger
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Versality under generalization

Versality is stable under generalization between finite type points for a
limit-preserving category fibred in groupoids with representable diagonal
and the strong Rim-Schlessinger property over a locally Noetherian base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
