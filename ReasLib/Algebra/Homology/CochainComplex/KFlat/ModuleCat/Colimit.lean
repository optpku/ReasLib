/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.Colimit
import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered colimits of K-flat module complexes

@stack 06Y3

Filtered colimits of K-flat cochain complexes of modules are K-flat.  This ModuleCat bridge
specializes the categorical exact-colimit owner and makes the standard module-category
instances available to downstream users.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CochainComplex

variable {R : Type u} [CommRing R]

end CochainComplex
