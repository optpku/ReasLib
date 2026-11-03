/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedLowerShriek
import StacksCheckRecall

/-!
# Lemma 104.3.1

On an algebraic stack, abelian and module lower shriek along the lisse-étale
and flat-fppf inclusions admit unbounded left derived functors, left adjoint
to exact derived inverse image, with `g⁻¹ Lg_! = id` and `g^* Lg_! = id`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack
open AlgebraicGeometry.GroupoidsOver CategoryTheory
open RingedSite.Cocontinuous

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} (X : GroupoidsOver S) 
variable [UnivLE.{u + 1, z}]

/- Lemma 104.3.1 (1): the functor g_! on abelian sheaves of the lisse-étale
site has an unbounded left derived functor
Lg_! : D(X_lisse,étale) ⥤ D(X_étale) which is left adjoint to g⁻¹ and
satisfies g⁻¹ Lg_! = id. -/

/- Lemma 104.3.1 (2): the functor g_! on modules of the lisse-étale site has an
unbounded left derived functor
Lg_! : D(𝒪_{X_lisse,étale}) ⥤ D(X_étale, 𝒪_X) which is left adjoint to g^*
and satisfies g^* Lg_! = id. -/

/- Lemma 104.3.1 (3): the functor g_! on abelian sheaves of the flat-fppf site
has an unbounded left derived functor
Lg_! : D(X_flat,fppf) ⥤ D(X_fppf) which is left adjoint to g⁻¹ and
satisfies g⁻¹ Lg_! = id. -/

/- Lemma 104.3.1 (4): the functor g_! on modules of the flat-fppf site has an
unbounded left derived functor
Lg_! : D(𝒪_{X_flat,fppf}) ⥤ D(𝒪_X) which is left adjoint to g^* and
satisfies g^* Lg_! = id. -/

/- Warning: it is not a priori clear that Lg_! on modules agrees with Lg_! on
abelian sheaves; the only canonical comparison is the derived underlying mate
of Remark 21.37.3, which is not asserted to be an isomorphism. -/

end AlgebraicGeometry.AlgebraicStack
