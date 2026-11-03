/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothLocal
public import stacks_project.Chap66.Lemma_66_7_1_EtaleLocal
public import stacks_project.Chap94.Definition_94_12_1_AlgebraicStack

/-!
# Smooth-local transfer for algebraic stacks

A smooth-local property of schemes transfers between surjective smooth scheme
atlases, arbitrary smooth scheme maps, and the corresponding algebraic-space
tests of an algebraic stack.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- There exists a scheme `U` over `S` and a surjective smooth morphism
`GroupoidsOver.slice U ⟶ X` such that `U` has property `P`. -/

/- `existsSurjectiveSmooth P X` is the existence of a surjective smooth scheme
atlas with property `P`. -/

namespace existsSurjectiveSmooth

/- A surjective smooth scheme atlas with property `P` witnesses
`existsSurjectiveSmooth P X`. -/

/- An algebraic stack satisfying `existsSurjectiveSmooth P X` admits a
surjective smooth scheme atlas with property `P`. -/

end existsSurjectiveSmooth

/- Every smooth morphism from a scheme `U` over `S` to `X` has `P U.left`. -/

/- `forallSmooth P X` is the statement that every smooth morphism from a scheme
to `X` has property `P` on the source. -/

namespace forallSmooth

/- The universal smooth-scheme condition witnesses `forallSmooth P X`. -/

/- If `forallSmooth P X`, then every smooth morphism from a scheme `U` to `X`
has `P U.left`. -/

end forallSmooth

/- There exists an algebraic space `U` over `S` and a surjective smooth morphism
`U.toGroupoids ⟶ X` such that `U` has property `P`. -/

/- `existsSurjectiveSmoothSpace P X` is the existence of a surjective smooth
algebraic-space atlas with property `P`. -/

namespace existsSurjectiveSmoothSpace

/- A surjective smooth algebraic-space atlas with property `P` witnesses
`existsSurjectiveSmoothSpace P X`. -/

/- An algebraic stack satisfying `existsSurjectiveSmoothSpace P X` admits a
surjective smooth algebraic-space atlas with property `P`. -/

end existsSurjectiveSmoothSpace

/- Every smooth morphism from an algebraic space `U` over `S` to `X` has
property `P` on `U`. -/

/- `forallSmoothSpace P X` is the statement that every smooth morphism from an
algebraic space to `X` has property `P` on the source. -/

namespace forallSmoothSpace

/- The universal smooth algebraic-space condition witnesses
`forallSmoothSpace P X`. -/

/- If `forallSmoothSpace P X`, then every smooth morphism from an algebraic
space `U` to `X` has property `P` on `U`. -/

end forallSmoothSpace

end AlgebraicGeometry.AlgebraicStack
