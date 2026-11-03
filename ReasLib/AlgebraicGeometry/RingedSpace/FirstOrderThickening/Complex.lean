/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.Quotient
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Hom
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Complexes of first-order thickenings

A complex of first-order thickenings induces a zero composite on ideal modules and a
canonical trivialization of the first thickening. Short exactness is short exactness of
the contravariant ideal-module row.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.Hom (commRingSheafPushforwardMap)
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IsFirstOrderThickening

variable {X X₁ X₂ X₃ : RingedSpace.{u}}
variable {i₁ : X ⟶ X₁} {i₂ : X ⟶ X₂} {i₃ : X ⟶ X₃}
variable [IsFirstOrderThickening i₁] [IsFirstOrderThickening i₂]
variable [IsFirstOrderThickening i₃]

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- needs this private constructor to remain usable by the exposed trivialization definition.

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- needs this private constructor to remain usable by the exposed trivialization definition.

-- Local declaration justification (metaprogramming implementation): Lean's public module
-- elaboration needs access to the private sheaf-map constructor in this exposed body.

end AlgebraicGeometry.RingedSpace.IsFirstOrderThickening
