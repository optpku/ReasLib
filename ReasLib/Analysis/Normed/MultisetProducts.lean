/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Norms of multiset products

In a seminormed commutative ring with multiplicative norm and unit norm one, taking
the norm commutes with multiset products.
-/

public section

namespace Multiset

/-- The norm of a multiset product is the product of the norms when the norm is
multiplicative and sends one to one. -/
theorem norm_prod {R : Type*} [SeminormedCommRing R] [NormOneClass R] [NormMulClass R]
    (s : Multiset R) : ‖s.prod‖ = (s.map (fun v => ‖v‖)).prod :=
  map_multiset_prod (normHom : R →*₀ ℝ) s

end Multiset
