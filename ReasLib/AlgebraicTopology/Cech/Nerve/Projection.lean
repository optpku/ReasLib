/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.Cech.Existence
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Projections from Čech nerves

The existence predicate for a fixed Čech nerve stores one wide-pullback instance in every
degree. This leaf exposes the corresponding base and vertex projections without requiring
downstream statements to reconstruct those instances from the dependent family.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C]

namespace cechNerve

variable (f : Arrow C) [h : f.HasCechNerve]

/-- The projection from a degree of the Čech nerve to the factor indexed by a simplex vertex. -/
@[stacks 016E "Čech-nerve vertex projection", stacks 018I "Čech-nerve vertex projection", stacks 019P "Čech-nerve vertex projection"]
noncomputable def π (n : SimplexCategoryᵒᵖ) (i : Fin (n.unop.len + 1)) :
    f.cechNerve.obj n ⟶ f.left :=
  @WidePullback.π (Fin (n.unop.len + 1)) C _ f.right
    (fun _ ↦ f.left) (fun _ ↦ f.hom) (h n.unop.len) i

/-- The projection from a degree of the Čech nerve to the target of the underlying arrow. -/
@[stacks 016E "Čech-nerve base projection", stacks 018I "Čech-nerve base projection"]
noncomputable def base (n : SimplexCategoryᵒᵖ) :
    f.cechNerve.obj n ⟶ f.right :=
  @WidePullback.base (Fin (n.unop.len + 1)) C _ f.right
    (fun _ ↦ f.left) (fun _ ↦ f.hom) (h n.unop.len)

/-- Construct a morphism to one degree of a Čech nerve from a base map and a compatible family
of vertex maps. -/
@[stacks 016E "Čech-nerve degreewise lift", stacks 018I "Čech-nerve degreewise lift"]
noncomputable def lift {Z : C} (n : SimplexCategoryᵒᵖ)
    (b : Z ⟶ f.right) (p : Fin (n.unop.len + 1) → (Z ⟶ f.left))
    (w : ∀ i, p i ≫ f.hom = b) :
    Z ⟶ f.cechNerve.obj n :=
  @WidePullback.lift (Fin (n.unop.len + 1)) C _ f.right
    (fun _ ↦ f.left) (fun _ ↦ f.hom) (h n.unop.len) Z b p w

end cechNerve

namespace mapCechNerve

variable {f g : Arrow C} [f.HasCechNerve] [g.HasCechNerve]

end mapCechNerve

end CategoryTheory.Arrow
