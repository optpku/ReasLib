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

public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Homology
public import ReasLib.CategoryTheory.Pretriangulated.K0.Euler
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The Grothendieck Group of a Bounded Derived Category

The degree-zero embedding and the cohomological Euler characteristic give inverse maps between
the abelian Grothendieck group of `A` and the triangulated Grothendieck group of
`DerivedCategory.Bounded A`.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open scoped BigOperators

noncomputable section

universe w v u

namespace CategoryTheory.DerivedCategory.Bounded.K0

variable (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

namespace Euler

/-- Degree-zero cohomology on the bounded derived category has bounded shift support at every
object. -/
@[stacks 0FCP]
theorem hasFiniteSupport (X : DerivedCategory.Bounded A) :
    (DerivedCategory.Bounded.homologyFunctor A 0).shiftVanishingBounded X := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (DerivedCategory.bounded_iff X.obj).mp X.property
  constructor
  · refine ⟨a - 1, fun i hi ↦ ?_⟩
    exact (ha i (by omega)).of_iso
      (((DerivedCategory.Bounded.homologyFunctor A 0).isoShift i).app X)
  · refine ⟨b + 1, fun i hi ↦ ?_⟩
    exact (hb i (by omega)).of_iso
      (((DerivedCategory.Bounded.homologyFunctor A 0).isoShift i).app X)

/-- The Euler class of a bounded derived object, expressed as the finite alternating sum of its
cohomology classes. -/
@[stacks 0FCP]
noncomputable def value (X : DerivedCategory.Bounded A) : GrothendieckGroup A :=
  ∑ᶠ i : ℤ, i.negOnePow •
    GrothendieckGroup.of
      ((DerivedCategory.Bounded.homologyFunctor A i).obj X)

end Euler

end CategoryTheory.DerivedCategory.Bounded.K0
