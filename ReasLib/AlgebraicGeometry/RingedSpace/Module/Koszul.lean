/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Koszul.Monoid
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes on ringed spaces

The topology-independent Koszul complex and its commutative algebra structure are owned by
`SheafOfModules.RingedSite.Koszul`.  This file contains only the genuinely topological
specialization: the morphism from a finite free module sheaf to the structure sheaf determined by
global sections, and the corresponding Koszul complex and commutative algebra.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Koszul

variable {X : RingedSpace.{u}} {n : ℕ}

-- Universe-bounded tensor-colimit preservation makes the induced structures larger.
set_option synthInstance.maxSize 1024

end AlgebraicGeometry.RingedSpace.Koszul
