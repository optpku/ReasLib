/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Refinement
import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Affine
import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChosenPresentation.Limits
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable (B : AlgebraicGeometry.BigProetaleSite.{u}) (S : B.carrier)

/- Use the original bounded small carrier. The integer-spectrum representation
is constructed from its empty-diagram limit, rather than assumed as input. -/
@[stacks 098M] #check
  (B.exists_specZ : ∃ Z : B.carrier,
    Nonempty (B.toScheme.obj Z ≅ Spec (CommRingCat.of (ULift.{u} ℤ))))

/- Lemma 61.12.10 (1): the carrier of the chosen big pro-étale site has fibre products. -/

/- Lemma 61.12.10 (2): the functor from the chosen big pro-étale carrier to schemes
commutes with fibre products. -/

/- Lemma 61.12.10 (3): the chosen big pro-étale site of `S` has fibre products. -/

/- Lemma 61.12.10 (4): the functor from the chosen big pro-étale site of `S` to schemes
commutes with fibre products. -/

/- Lemma 61.12.10 (5): the chosen small pro-étale site of `S` has fibre products. -/

/- Lemma 61.12.10 (6): the functor from the chosen small pro-étale site of `S` to schemes
commutes with fibre products. -/

/- Lemma 61.12.10 (7): the chosen big affine pro-étale site of `S` has fibre products. -/

/- Lemma 61.12.10 (8): the functor from the chosen big affine pro-étale site of `S` to
schemes commutes with fibre products. -/

/- Lemma 61.12.10 (9): the chosen big pro-étale carrier has equalizers. -/

/- Lemma 61.12.10 (10): the functor from the chosen big pro-étale carrier to schemes
commutes with equalizers. -/

/- Lemma 61.12.10 (11): the chosen big pro-étale site of `S` has equalizers. -/

/- Lemma 61.12.10 (12): the functor from the chosen big pro-étale site of `S` to schemes
commutes with equalizers. -/

/- Lemma 61.12.10 (13): the chosen small pro-étale site of `S` has equalizers. -/

/- Lemma 61.12.10 (14): the functor from the chosen small pro-étale site of `S` to
schemes commutes with equalizers. -/

/- Lemma 61.12.10 (15): the identity object `S/S` is final in the chosen big pro-étale site. -/

/- Lemma 61.12.10 (16): the identity object `S/S` is final in the chosen small pro-étale site. -/

/- Lemma 61.12.10 (17): a represented `Spec (ULift ℤ)` is final in the chosen big
pro-étale carrier. -/

/- Lemma 61.12.10 (18): that final object agrees with `Spec (ULift ℤ)` in the
category of schemes. -/
@[stacks 098M] #check
  (B.specZIso : B.toScheme.obj B.specZ ≅ Spec (CommRingCat.of (ULift.{u} ℤ)))
