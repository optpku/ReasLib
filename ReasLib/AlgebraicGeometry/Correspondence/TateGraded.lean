/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Correspondence.Graded
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Finite

/-!
# Degrees for Tate-graded correspondences

The degree from a Tate index `a` to an index `b` is the difference `b - a`.
The identity has degree zero, and the differences add under composition:
`(b - a) + (c - b) = c - a`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

namespace TateGraded

/-- The identity-degree arithmetic for Tate-graded correspondences. -/
theorem degree_id (n : ℤ) : 0 = n - n := by omega

/-- The composition-degree arithmetic for Tate-graded correspondences. -/
theorem degree_comp (a b c : ℤ) : (b - a) + (c - b) = c - a := by omega

end TateGraded

end AlgebraicGeometry.Correspondence
