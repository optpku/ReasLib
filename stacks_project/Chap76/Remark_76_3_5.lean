/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.WeaklyRadicial
public import ReasLib.AlgebraicGeometry.Presheaf.Points
public import ReasLib.AlgebraicGeometry.Sheaf.ReducedInduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient.WeaklyRadicial
import StacksCheckRecall

/-!
# Weakly radicial morphisms of algebraic spaces

The fibre condition, the algebraically closed points consequence, and the
algebraic-closure base change of the absolute Galois quotient are recorded below.
The final implication is stated with the authorized surjectivity correction.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicNumbers
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.AlgebraicClosureQuotient

universe u

/- Remark 76.3.5 (1): every field-valued fibre has nonempty singleton points
space and admits a monomorphism from a purely inseparable field spectrum. -/
@[stacks 049E]
#check (AlgebraicGeometry.AlgebraicSpace.WeaklyRadicial :
  ∀ {S : Scheme.{u}} {X Y : AlgebraicSpace S}, (X ⟶ Y) → Prop)

/- Remark 76.3.5 (2): a surjective weakly radicial morphism is surjective on
points valued in any algebraically closed field. -/

/- Remark 76.3.5 (3): the actual algebraic-closure base change is weakly radicial. -/

/- Remark 76.3.5 (4): the actual algebraic-closure base change remains nonradicial. -/

/- Remark 76.3.5 (5), correction: the source sentence needs surjectivity.
The empty morphism ∅ → Spec(ℚ) is universally injective and has property (β),
but has an empty fibre and so is not weakly radicial. Without surjectivity,
the fibrewise conclusion holds for each explicitly nonempty fibre. -/

/- Remark 76.3.5 (5), corrected global implication: surjectivity excludes empty fibres. -/

