/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Coextension
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.RHom
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Homology
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory
open DerivedCategory.InternalHom

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedCoextension

variable {A B : Type u} [CommRing A] [CommRing B]

end CategoryTheory.ModuleCat.DerivedCoextension
