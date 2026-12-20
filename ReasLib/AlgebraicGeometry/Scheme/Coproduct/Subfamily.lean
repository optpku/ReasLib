/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Subfamilies of coproducts of schemes

This file owns the canonical inclusion of a subfamily coproduct into the full coproduct.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.Coproduct

/-- The coproduct of the members of `X` whose indices lie in `J`. -/
@[stacks 03DP "coproduct subfamily"]
noncomputable abbrev subfamily {ι : Type u} [Small.{v} ι]
    (X : ι → Scheme.{v}) (J : Set ι) : Scheme.{v} :=
  ∐ fun j : J ↦ X j

/-- The canonical inclusion of a subfamily coproduct into the full coproduct. -/
@[stacks 03DP "inclusion of a subfamily coproduct"]
noncomputable abbrev inclusion {ι : Type u} [Small.{v} ι]
    (X : ι → Scheme.{v}) (J : Set ι) : subfamily X J ⟶ ∐ X :=
  Sigma.map' Subtype.val (fun j ↦ 𝟙 (X j))

/-- The summands met by a morphism into a coproduct of schemes. -/
@[stacks 03DP "support in a coproduct"]
def support {ι : Type u} [Small.{v} ι] (X : ι → Scheme.{v})
    {Y : Scheme.{v}} (f : Y ⟶ ∐ X) : Set ι :=
  {i | ∃ y : Y, f.base y ∈ Set.range (Sigma.ι X i).base}

end AlgebraicGeometry.Scheme.Coproduct
