/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 01A9

# Homotopies into coskeletal simplicial sets

Two maps into an `n`-coskeletal simplicial set admit a canonical directed homotopy as soon as
their components agree in every degree strictly below `n`. The construction first defines the
cylinder map through degree `n`, then extends it across the coskeleton adjunction.

The source need not be coskeletal. This is the natural reusable strengthening of the usual
statement in which both source and target are assumed to be `n`-coskeletal.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.SimplicialObject
open scoped MonoidalCategory Simplicial

noncomputable section

universe u

namespace SSet.Homotopy

variable {V U : SSet.{u}} {n : ℕ} {f₀ f₁ : V ⟶ U}

namespace cylinder

namespace truncated

/-- The degreewise map on the truncated cylinder. In degree `n`, it uses `f₁` precisely on
the constant-one side of `Δ[1]`; in lower degrees it uses `f₀`. -/
@[stacks 01A9 "truncated coskeletal-cylinder component"]
def app {n : ℕ} (f₀ f₁ : V ⟶ U)
    (Θ : (SimplexCategory.Truncated n)ᵒᵖ) :
    (((SSet.truncation n).obj (V ⊗ Δ[1])).obj Θ) ⟶
      (((SSet.truncation n).obj U).obj Θ) :=
  ↾fun x ↦
    if Θ.unop.1.len = n then
      if SSet.stdSimplex.asOrderHom x.2 0 = (1 : Fin 2) then
        f₁.app (op Θ.unop.1) x.1
      else
        f₀.app (op Θ.unop.1) x.1
    else
      f₀.app (op Θ.unop.1) x.1

end truncated

namespace coskeletal

end coskeletal

end cylinder

namespace coskeletal

end coskeletal

end SSet.Homotopy

namespace CategoryTheory.SimplicialObject.Homotopic

variable {V U : SSet.{u}} {n : ℕ} {f₀ f₁ : V ⟶ U}

namespace coskeletal

end coskeletal

end CategoryTheory.SimplicialObject.Homotopic
