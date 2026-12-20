/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Local
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom Equivalences for Local and Colocal Objects

An object local with respect to a morphism property turns precomposition by every morphism in
that property into a bijection.  This file promotes that bijection to a reusable equivalence and
exposes its canonical extension API.  The dual construction gives lifts into colocal sources.
-/

@[expose] public section

universe v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

namespace isLocal

/-- Precomposition by a morphism in `W`, with a `W`-local target, as a Hom equivalence. -/
@[simps! apply]
noncomputable def homEquiv {X Y : C} {f : X ⟶ Y} (hf : W f) (Z : C)
    (hZ : W.isLocal Z) : (Y ⟶ Z) ≃ (X ⟶ Z) :=
  Equiv.ofBijective (fun g ↦ f ≫ g) (hZ f hf)

/-- Extend a morphism into a local object across a morphism in `W`. -/
noncomputable def extension {X Y Z : C} {f : X ⟶ Y} (hf : W f)
    (hZ : W.isLocal Z) (g : X ⟶ Z) : Y ⟶ Z :=
  (homEquiv hf Z hZ).symm g

end isLocal

namespace isColocal

/-- Postcomposition by a morphism in `W`, with a `W`-colocal source, as a Hom equivalence. -/
@[simps! apply]
noncomputable def homEquiv {Y Z : C} {g : Y ⟶ Z} (hg : W g) (X : C)
    (hX : W.isColocal X) : (X ⟶ Y) ≃ (X ⟶ Z) :=
  Equiv.ofBijective (fun f ↦ f ≫ g) (hX g hg)

/-- Lift a morphism from a colocal object through a morphism in `W`. -/
noncomputable def lift {X Y Z : C} {g : Y ⟶ Z} (hg : W g)
    (hX : W.isColocal X) (f : X ⟶ Z) : X ⟶ Y :=
  (homEquiv hg X hX).symm f

end isColocal

end CategoryTheory.MorphismProperty

