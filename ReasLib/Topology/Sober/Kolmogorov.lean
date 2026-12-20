/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Sober.Soberification
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Kolmogorov Reflection through Soberification

The range of the point-closure map realizes the Kolmogorov reflection and has
the expected universal property for continuous maps into `T0Space`s.
-/

@[expose] public section

universe u v

open Set TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

section

variable {Y : Type v} [TopologicalSpace Y] [T0Space Y]

/-- A continuous map to a Kolmogorov space identifies inseparable points. -/
theorem ContinuousMap.eq_of_inseparable (f : C(X, Y)) (x y : X)
    (hxy : Inseparable x y) : f x = f y :=
  (hxy.map f.continuous).eq

/-- The canonical continuous factorization of a map through the Kolmogorov reflection. -/
def SeparationQuotient.liftContinuous (f : C(X, Y)) : C(SeparationQuotient X, Y) :=
  ⟨SeparationQuotient.lift f (ContinuousMap.eq_of_inseparable f),
    SeparationQuotient.continuous_lift f.continuous⟩

/-- The canonical factor through the Kolmogorov reflection extends the original map. -/
@[simp]
theorem SeparationQuotient.liftContinuous_comp_mk (f : C(X, Y)) :
    (SeparationQuotient.liftContinuous f).comp
      (SeparationQuotient.mkContinuous (X := X)) = f := by
  ext x
  rfl

/-- A continuous map out of the Kolmogorov reflection is determined by its composite with the
quotient map. -/
theorem SeparationQuotient.liftContinuous_unique (f : C(X, Y))
    (g : C(SeparationQuotient X, Y))
    (hg : g.comp (SeparationQuotient.mkContinuous (X := X)) = f) :
    g = SeparationQuotient.liftContinuous f := by
  ext q
  obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
  exact DFunLike.congr_fun hg x

end
