/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType.Neighborhood
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent.Closure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Neighborhood properties of morphisms of finite-type module sheaves

The kernel of a map from a finite-type module sheaf to a coherent one is finite type. The generic
finite-kernel neighborhood criterion therefore turns injectivity at a stalk into monomorphy on a
neighborhood. The statement only requires a topological space with an arbitrary sheaf of rings.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace SheafOfModules.Hom

variable {X : TopCat.{u}} {R : X.Sheaf RingCat.{u}}
variable {G F : SheafOfModules.{u} R}

end SheafOfModules.Hom
