/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int
public import ReasLib.RingTheory.Ideal.Principal
import Mathlib.Tactic.CrossRefAttribute

/-!
# The non-triangulated eta counterexample

This file owns the explicit two-term triangle used to show that the
Berthelot--Ogus eta operator need not preserve distinguished triangles.  The
carrier objects and all three maps are concrete; only closure, commutativity,
and distinguishedness assertions are deferred as proposition-valued proof
obligations.

@stack 0GSN
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated ComplexShape HomologicalComplex ZeroObject
open scoped nonZeroDivisors

noncomputable section

universe u

namespace CochainComplex.BerthelotOgus.Int.Counterexample

variable {A : Type u} [CommRing A]

/-- The property of `A`-modules on which multiplication by `f` is injective. -/
@[stacks 0GSN "f-torsion-free module property"]
abbrev moduleProperty (f : A) : ObjectProperty (ModuleCat.{u} A) :=
  fun M ↦ IsSMulRegular M f

/-- The full subcategory of `f`-torsion-free `A`-modules. -/
@[stacks 0GSN "category of f-torsion-free modules"]
abbrev ModuleCategory (f : A) := (moduleProperty f).FullSubcategory

/-- The homotopy category of cochain complexes of `f`-torsion-free modules. -/
@[stacks 0GSN "homotopy category of f-torsion-free modules"]
abbrev KCategory (f : A) :=
  HomotopyCategory (ModuleCategory f) (ComplexShape.up ℤ)

/-- The functor forgetting `f`-torsion-freeness on homotopy categories. -/
@[stacks 0GSN "inclusion into the ambient module homotopy category"]
abbrev inclusion (f : A) :
    KCategory f ⥤ HomotopyCategory (ModuleCat.{u} A) (ComplexShape.up ℤ) :=
  ((moduleProperty f).ι).mapHomotopyCategory (ComplexShape.up ℤ)

/-- The principal ideal `(f)` as an `A`-module. -/
@[stacks 0GSN "principal-ideal module in the eta counterexample"]
abbrev idealObject (f : A) : ModuleCat.{u} A := ModuleCat.of A (principalIdeal f)

/-- Multiplication by `f`, with codomain the principal ideal `(f)`. -/
@[stacks 0GSN "multiplication into the principal ideal"]
abbrev idealMul (f : A) : ModuleCat.of A A ⟶ idealObject f :=
  ModuleCat.ofHom
    (LinearMap.toSpanSingleton A (idealObject f)
      (⟨f, Ideal.subset_span (Set.mem_singleton f)⟩ : idealObject f))

/-- Multiplication by `f` on the principal ideal `(f)`. -/
@[stacks 0GSN "multiplication on the principal ideal"]
abbrev idealSelfMul (f : A) : idealObject f ⟶ idealObject f :=
  ModuleCat.ofHom (f • LinearMap.id)

end CochainComplex.BerthelotOgus.Int.Counterexample
