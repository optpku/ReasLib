/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.Scheme.Algebraic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.RingTheory.Normal.Nagata
public import ReasLib.RingTheory.Normalization.Basic

/-!
# Normalization Invariants of Schemes over a Field

This leaf provides pointwise normalization invariants by applying the
ring-theoretic construction to scheme stalks.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

noncomputable section

variable {k : Type u} [Field k]

/-- The pointwise `δ`-invariant of a scheme over a field is
the normalization `δ`-invariant of its stalk. -/
@[stacks 0C1T]
noncomputable def deltaInvariantAt
    (X : Over (Spec (CommRingCat.of k))) (x : X.left) : ℕ∞ :=
  Normalization.deltaInvariant (stalkRing X x)

end

end AlgebraicGeometry.SchemeOverField
