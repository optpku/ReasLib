/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Proper smooth families

`Scheme.Hom.IsProperSmoothFamily f n` expresses that the base is quasi-compact and
quasi-separated, that `f` is proper and smooth of relative dimension `n`, and that
every scheme-theoretic fibre is nonempty.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- A proper smooth family of relative dimension `n` over a quasi-compact,
quasi-separated base has nonempty fibres. -/
def IsProperSmoothFamily {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) : Prop :=
  CompactSpace S ∧ QuasiSeparatedSpace S ∧ IsProper f ∧ Smooth f ∧
    RelativeDimension f n ∧ ∀ s : S, Nonempty (f.fiber s)

end AlgebraicGeometry.Scheme.Hom
