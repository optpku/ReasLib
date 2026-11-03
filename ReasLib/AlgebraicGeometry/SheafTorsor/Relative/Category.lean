/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.AlgebraicGeometry.SheafTorsor.Relative.Group
public import Mathlib.CategoryTheory.Category.Cat

/-!
# The fibered category of relative sheaf torsors

Objects of `𝒢/ℬ-Torsors` are triples `(U, b, ℱ)` with `ℱ` a
`U ×_{b,ℬ} 𝒢`-torsor on `(Sch/U)_fppf`. Morphisms are pairs `(f, g)` with
`b = b' ∘ f` and `g : f⁻¹ℱ' ≅ ℱ` an equivariant isomorphism of sheaves.
The forgetful functor sends `(U, b, ℱ)` to `U`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.SheafTorsors (inverseImage inverseImageId inverseImageComp)

noncomputable section

universe u

namespace AlgebraicGeometry.SheafTorsorsOver

variable {S : Scheme.{u}} {ℬ : Sheaf (Scheme.fppfTopology.over S) (Type u)}
variable (𝒢 : Grp (Over ℬ))

end AlgebraicGeometry.SheafTorsorsOver
