/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.Rev
public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.MinusTwoIndex

/-!
# Weighted linear chains

An embedding of a finite ordered set into the indices of a numerical type
specifies a chain. `IsLinearChainConfiguration` requires zero intersection
between nonconsecutive vertices and allows three patterns for the weights.
The weights and consecutive intersections can all equal a common weight.
Alternatively, the last vertex can have twice the common weight, with a
doubled intersection at the last edge, or half the common weight, with
all consecutive intersections equal to the common weight.
-/

@[expose] public section

namespace NumericalType

/-- The three possible weighted configurations of a linearly ordered chain in a
numerical type. -/
public def IsLinearChainConfiguration (T : NumericalType) {t : ℕ}
    (v : Fin t ↪ Fin T.n) : Prop :=
  (∃ w : ℕ,
    (∀ r, T.weight (v r) = w) ∧
    (∀ r s, r.val + 1 = s.val → T.intersection (v r) (v s) = w) ∧
    (∀ r s, r.val + 1 < s.val → T.intersection (v r) (v s) = 0)) ∨
  (∃ w : ℕ,
    (∀ r, r.val + 1 < t → T.weight (v r) = w) ∧
    (∀ r, r.val + 1 = t → T.weight (v r) = 2 * w) ∧
    (∀ r s, r.val + 1 = s.val → s.val + 1 < t →
      T.intersection (v r) (v s) = w) ∧
    (∀ r s, r.val + 1 = s.val → s.val + 1 = t →
      T.intersection (v r) (v s) = 2 * w) ∧
    (∀ r s, r.val + 1 < s.val → T.intersection (v r) (v s) = 0)) ∨
  (∃ w : ℕ,
    (∀ r, r.val + 1 < t → T.weight (v r) = 2 * w) ∧
    (∀ r, r.val + 1 = t → T.weight (v r) = w) ∧
    (∀ r s, r.val + 1 = s.val → T.intersection (v r) (v s) = 2 * w) ∧
    (∀ r s, r.val + 1 < s.val → T.intersection (v r) (v s) = 0))

end NumericalType
