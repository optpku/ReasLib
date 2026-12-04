/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.PowerQuotient.Module
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.FlatPullbackSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.RingedSpace
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completion and formal functions

This module re-exports the constructions used to compare cohomology and adic
completion for proper morphisms over Noetherian bases. Its imports cover
coherent modules, thickenings defined by powers of ideals, and derived
sections under flat pullback. Adic completion and Milnor triangles provide
the algebraic and derived inverse-limit constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open SheafOfModules.RingedSite.IdealSheaf
open SheafOfModules.RingedSite.IdealSheaf.PowerQuotientModule

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived
namespace DerivedCompletion

end DerivedCompletion
end AlgebraicGeometry.Scheme.ModuleDerived

end
