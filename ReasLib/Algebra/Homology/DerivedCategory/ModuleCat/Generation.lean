/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.CategoryTheory.Filtration.Complex.Definition
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors
public import ReasLib.CategoryTheory.Filtration.Exhaustive
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.Resolution
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Generation of the derived category of modules by the regular module

Every cochain complex of modules has an exhaustive split filtered model whose
graded pieces are coproducts of shifts of the regular module.  Consequently,
the degree-zero regular module weakly generates the unbounded derived category.

@stack 09PB
-/

noncomputable section

open CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated

universe u

-- Local instance justification (instance diamond): all degree-zero embeddings and shifts below
-- use Mathlib's standard derived-category presentation.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.ModuleCat

variable {R : Type u} [Ring R]

/-- The regular `R`-module placed in cohomological degree zero. -/
@[stacks 09PB "degree-zero regular module"]
abbrev ringSingle (R : Type u) [Ring R] : DerivedCategory (ModuleCat R) :=
  ModuleCat.single0 (ModuleCat.of R R)

end CategoryTheory.ModuleCat
