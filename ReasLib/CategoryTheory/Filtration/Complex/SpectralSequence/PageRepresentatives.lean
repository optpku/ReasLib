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

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtration.Complex.Definition
public import ReasLib.CategoryTheory.Filtration.HomologicalComplex.Functors
public import ReasLib.CategoryTheory.Filtration.Morphism.PageRepresentatives
public import ReasLib.CategoryTheory.Subobject.Quotient.Intersection

/-!
# Page Representatives of a Filtered Complex

This file defines the cycle, boundary, and quotient representatives of a finite spectral-sequence
page. It also records the representation-independent conditions for page differentials and maps
induced by filtered-complex morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace FilteredComplex

/-- The representative in `(K.X n).X` of the page-cycle object. -/
@[stacks 012M "finite-page cycle representative"]
abbrev Page.Representative.cycle (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Subobject ((K.X n).X) :=
  (K.d n (n + 1)).cycleRepresentative r p

/-- The strict part of the page-cycle representative, before adjoining the filtration-negligible
summand in degree `p + 1`. -/
@[stacks 012M "strict finite-page cycle representative"]
abbrev Page.Representative.strictCycle (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Subobject ((K.X n).X) :=
  FilteredObject.Hom.Page.strictCycle (K.d n (n + 1)) r p

/-- The representative in `(K.X n).X` of the page-boundary object. -/
@[stacks 012M "finite-page boundary representative"]
abbrev Page.Representative.boundary (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    Subobject ((K.X n).X) :=
  (K.d (n - 1) n).boundaryRepresentative r p

/-- The explicit page object attached to a filtered complex, represented canonically as
`Zᵣ / (Bᵣ ⊓ Zᵣ)`. The theorem `Page.Representative.boundary_le_cycle` identifies this with the
textbook quotient `Zᵣ / Bᵣ` without making the object depend on an unfinished proof. -/
@[stacks 012M "finite-page quotient representative"]
noncomputable abbrev Page.Representative.quotient (K : FilteredComplex C) (r : ℕ) (n p : ℤ) : C :=
  FilteredObject.Hom.Page.quotient (K.d (n - 1) n) (K.d n (n + 1)) r p

/-- The canonical quotient map from the cycle representative to
`Page.Representative.quotient K r n p`. -/
@[stacks 012M "finite-page quotient projection"]
noncomputable abbrev Page.Representative.toQuotient (K : FilteredComplex C) (r : ℕ) (n p : ℤ) :
    (Page.Representative.cycle K r n p : C) ⟶ Page.Representative.quotient K r n p :=
  FilteredObject.Hom.Page.toQuotient (K.d (n - 1) n) (K.d n (n + 1)) r p

/-- A map between explicit page representatives is induced by a filtered-complex morphism when
its degree-`n` component induces the corresponding generic map of a composable filtered pair. -/
@[stacks 012M "finite-page morphism inducedness"]
def Page.Map.IsInduced {K L : FilteredComplex C} (α : K ⟶ L) (r : ℕ) (n p : ℤ)
    (γ : Page.Representative.quotient K r n p ⟶ Page.Representative.quotient L r n p) : Prop :=
  FilteredObject.Hom.Page.Map.IsInduced
    (f0 := K.d (n - 1) n) (f1 := K.d n (n + 1))
    (g0 := L.d (n - 1) n) (g1 := L.d n (n + 1))
    (α.f n) r p γ

end FilteredComplex

end CategoryTheory
