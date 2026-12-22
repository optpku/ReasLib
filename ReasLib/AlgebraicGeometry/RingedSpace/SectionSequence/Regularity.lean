/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Regular.RegularSequence
public import ReasLib.RingTheory.Sequence.Koszul.Family
public import ReasLib.RingTheory.Sequence.QuasiRegular.Basic

/-!
# Regular finite families of sections on ringed spaces

This module expresses regularity conditions for a finite family of sections by applying the
corresponding commutative-algebra condition to its germs at every point.
-/

@[expose] public section

universe u

open Opposite TopologicalSpace

namespace AlgebraicGeometry.RingedSpace.SectionSequence

variable {X : RingedSpace.{u}} {U : Opens X} {r : ℕ}

/-- The ordered family of germs at a point of a finite family of sections on an open. -/
noncomputable def germFamily (f : Fin r → X.presheaf.obj (op U)) (x : X) (hx : x ∈ U) :
    Fin r → X.presheaf.stalk x :=
  fun i ↦ X.presheaf.germ U x hx (f i)

/-- A finite family of sections is regular when its germ family is weakly regular at every point
of its open domain. -/
def IsRegular (f : Fin r → X.presheaf.obj (op U)) : Prop :=
  ∀ (x : X) (hx : x ∈ U),
    RingTheory.Sequence.IsWeaklyRegular (X.presheaf.stalk x)
      (List.ofFn (germFamily f x hx))

namespace IsRegular

end IsRegular

namespace IsKoszulRegular

end IsKoszulRegular

namespace IsH1Regular

end IsH1Regular

end AlgebraicGeometry.RingedSpace.SectionSequence
