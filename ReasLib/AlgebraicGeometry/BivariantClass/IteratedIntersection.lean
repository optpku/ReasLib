/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.IteratedIntersection

/-!
# Degrees of iterated intersections

`IteratedIntersection.degree` sums the integer degrees of a nonempty ordered
family indexed by `Fin (n + 1)`. The recursion adds the last degree to the degree
of the preceding subfamily, with a singleton contributing its sole degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.IteratedIntersection

open Scheme.IteratedIntersection

/-- The degree of an ordered nonempty finite family, accumulated from the last
member toward the first. -/
def degree : {n : ℕ} → (Fin (n + 1) → ℤ) → ℤ
  | 0, p => p 0
  | n + 1, p => p (Fin.last (n + 1)) + degree (fun j ↦ p j.castSucc)

end AlgebraicGeometry.BivariantClass.IteratedIntersection
