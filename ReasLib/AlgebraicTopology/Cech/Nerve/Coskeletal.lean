/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.Cech.Nerve.Projection
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmentation
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Coskeletal
public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 018I

# Coskeletality of Cech nerves

Maps into a Cech nerve are classified by a single degree-zero map satisfying the two-face
compatibility condition.  These data form a presheaf on simplicial objects and vary functorially
with the underlying arrow.  A fixed Cech nerve represents its classifier presheaf; under uniform
existence the pointwise representations assemble into a Yoneda isomorphism.  The classification
is exposed independently of its consequence that every Cech nerve is `1`-coskeletal.
-/

@[expose] public section

open CategoryTheory.Limits Opposite
open CategoryTheory.SimplicialObject
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.Arrow

variable {C : Type u} [Category.{v} C]
variable (f : Arrow C)

namespace cechNerve

/-- A degree-zero map into the left object of `f` whose composites with the two faces agree after
composition with `f`. -/
@[stacks 018I "compatible degree-zero Cech-nerve datum"]
abbrev CompatibleZeroSimplex (V : SimplicialObject C) :=
  { g0 : V _⦋0⦌ ⟶ f.left //
    V.δ 0 ≫ g0 ≫ f.hom = V.δ 1 ≫ g0 ≫ f.hom }

namespace CompatibleZeroSimplex

/-- Regard a compatible Cech-nerve zero-simplex as the compatible degree-zero datum for the
augmentation obtained by composing with the underlying arrow. -/
@[stacks 018I "compatible Cech datum induces augmentation data"]
def toAugmentation {V : SimplicialObject C} (e : CompatibleZeroSimplex f V) :
    SimplicialObject.Augmentation.Compatible V f.right :=
  ⟨e.1 ≫ f.hom, e.2⟩

end CompatibleZeroSimplex

namespace zeroSimplex

namespace presheaf

end presheaf

end zeroSimplex

variable [f.HasCechNerve]

namespace zeroSimplex

section Uniform

variable [∀ g : Arrow C, g.HasCechNerve]

end Uniform

end zeroSimplex

namespace truncation

end truncation

end cechNerve

end CategoryTheory.Arrow
