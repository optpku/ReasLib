/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Products of submodules

For submodules `P` and `Q` of vector spaces over a common field,
`Submodule.prodSubtypeToProd` sends an element of `P.prod Q` to its two
coordinates in `P × Q`. Pairing coordinates gives the inverse, so this
linear map is bijective.

When the ambient vector spaces are finite-dimensional,
`Submodule.finrank_prod_subtype` shows that the dimension of `P.prod Q`
is the sum of the dimensions of `P` and `Q`.
-/

@[expose] public section

namespace Submodule

/-- The two projections of an
element of a product submodule lie in their respective factors. -/
private lemma prod_fst_mem
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) (x : ↥(P.prod Q)) : x.1.1 ∈ P := by
  -- Product-submodule membership records membership of each coordinate.
  exact (Submodule.mem_prod.mp x.2).1

/-- The second projection of a
product-submodule element lies in the second factor. -/
private lemma prod_snd_mem
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) (x : ↥(P.prod Q)) : x.1.2 ∈ Q := by
  -- Product-submodule membership records membership of each coordinate.
  exact (Submodule.mem_prod.mp x.2).2

/-- Pairing elements of two
submodules gives an element of their product submodule. -/
private lemma prod_pair_mem
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) (x : P × Q) :
    ((x.1 : M), (x.2 : N)) ∈ P.prod Q := by
  -- Both coordinates carry precisely the membership certificates required by `Submodule.prod`.
  exact Submodule.mem_prod.mpr ⟨x.1.2, x.2.2⟩

/-- The subtype of a product
submodule maps linearly to the product of the two subtypes. -/
def prodSubtypeToProd
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) : ↥(P.prod Q) →ₗ[𝕜] P × Q :=
  (LinearMap.codRestrict P
      ((LinearMap.fst 𝕜 M N).comp (P.prod Q).subtype)
      (by exact prod_fst_mem P Q)).prod
    (LinearMap.codRestrict Q
      ((LinearMap.snd 𝕜 M N).comp (P.prod Q).subtype)
      (by exact prod_snd_mem P Q))

/-- The canonical linear map from
a product submodule to the product of its factors is bijective. -/
lemma prodSubtypeToProd_bijective
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) :
    Function.Bijective (prodSubtypeToProd P Q) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : P × Q ↦ ((z.1 : M), (z.2 : N))) hxy
  · intro y
    let x : ↥(P.prod Q) :=
      ⟨((y.1 : M), (y.2 : N)), prod_pair_mem P Q y⟩
    refine ⟨x, ?_⟩
    -- The two coordinate projections recover the original subtype elements.
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

/-- The finrank of a product
submodule is the sum of the finranks of its factors. -/
lemma finrank_prod_subtype
    {𝕜 M N : Type*} [Field 𝕜] [AddCommGroup M] [AddCommGroup N]
    [Module 𝕜 M] [Module 𝕜 N] [Module.Finite 𝕜 M] [Module.Finite 𝕜 N]
    (P : Submodule 𝕜 M) (Q : Submodule 𝕜 N) :
    Module.finrank 𝕜 ↥(P.prod Q) = Module.finrank 𝕜 P + Module.finrank 𝕜 Q := by
  let e := LinearEquiv.ofBijective (prodSubtypeToProd P Q)
    (prodSubtypeToProd_bijective P Q)
  -- Transport finrank across the canonical equivalence, then use the ambient product formula.
  calc
    Module.finrank 𝕜 ↥(P.prod Q) = Module.finrank 𝕜 (P × Q) := e.finrank_eq
    _ = Module.finrank 𝕜 P + Module.finrank 𝕜 Q := Module.finrank_prod

end Submodule
