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
# Coprojections into Cech conerves

The existence predicate for a fixed Cech conerve stores one wide-pushout instance in every
degree. This leaf exposes the corresponding head and vertex coprojections together with the
degreewise universal property, without requiring downstream statements to reconstruct those
instances from the dependent family.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C]

namespace cechConerve

variable (f : Arrow C) [h : f.HasCechConerve]

/-- The coprojection from the factor indexed by a simplex vertex into a degree of the Cech
conerve. -/
@[stacks 016N "Cech-conerve vertex coprojection", stacks 019Z "Cech-conerve vertex coprojection"]
noncomputable def ι (n : SimplexCategory) (i : Fin (n.len + 1)) :
    f.right ⟶ f.cechConerve.obj n :=
  @WidePushout.ι (Fin (n.len + 1)) C _ f.left
    (fun _ ↦ f.right) (fun _ ↦ f.hom) (h n.len) i

/-- The coprojection from the source of the underlying arrow into a degree of the Cech
conerve. -/
@[stacks 016N "Cech-conerve head coprojection", stacks 019Z "Cech-conerve head coprojection"]
noncomputable def head (n : SimplexCategory) :
    f.left ⟶ f.cechConerve.obj n :=
  @WidePushout.head (Fin (n.len + 1)) C _ f.left
    (fun _ ↦ f.right) (fun _ ↦ f.hom) (h n.len)

/-- Construct a morphism from one degree of a Cech conerve from a head map and a compatible
family of vertex maps. -/
@[stacks 016N "Cech-conerve degreewise descent", stacks 019Z "Cech-conerve degreewise descent"]
noncomputable def desc {Z : C} (n : SimplexCategory)
    (b : f.left ⟶ Z) (p : Fin (n.len + 1) → (f.right ⟶ Z))
    (w : ∀ i, f.hom ≫ p i = b) :
    f.cechConerve.obj n ⟶ Z :=
  @WidePushout.desc (Fin (n.len + 1)) C _ f.left
    (fun _ ↦ f.right) (fun _ ↦ f.hom) (h n.len) Z b p w

end cechConerve

namespace mapCechConerve

variable {f g : Arrow C} [f.HasCechConerve] [g.HasCechConerve]

end mapCechConerve

end CategoryTheory.Arrow
