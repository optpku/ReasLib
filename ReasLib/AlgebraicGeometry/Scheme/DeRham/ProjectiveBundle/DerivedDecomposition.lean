/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Indexing the initial summands of a projective bundle decomposition

`initialIndex` embeds the indices of the first `r - 1` summands into
`Fin r` by keeping the same underlying natural number. All indices except
the last come from this inclusion when `r` is positive. The domain is
empty for `r = 0` and `r = 1`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open RingedSite.Hom
open AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
open scoped MonoidalCategory TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle

variable {S X P : Scheme.{u}}

variable {E : X.Modules} (f : X ⟶ S) (E : X.Modules) (r : ℕ)
variable (π : P ⟶ X) 

/-- The inclusion of the `t`-th initial summand into the full `r`-summand index. -/
def initialIndex (t : Fin (r - 1)) : Fin r :=
  Fin.castLE (Nat.sub_le r 1) t

-- Local instance justification (defeq pin): the shifted pullback/action formula uses the same canonical total-derived direct-image shift as its components.

end AlgebraicGeometry.Scheme.DeRham.ProjectiveBundle
