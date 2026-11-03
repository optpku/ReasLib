/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Etale
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

/- Lemma 76.5.2: Let `S` be a scheme. Let `i : Z ⟶ X` be an immersion. Let
`φ : U ⟶ X` be an étale morphism where `U` is a scheme. Set `Z_U = U ×_X Z`,
which is a locally closed subscheme of `U`. Then `C_{Z/X}|_{Z_U} = C_{Z_U/U}`
canonically and functorially in `U`. The identification is the isomorphism
`Hom.Conormal.restrictEtale` of quasi-coherent `𝒪_{Z_U}`-modules, with
`Z_U` realised as `pullback i φ` and restriction as `Modules.pullback` along
`Hom.Conormal.toZ`. -/

section

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S} (i : Z ⟶ X) [IsImmersion i]
variable {U : Over S} (φ : ofOver U ⟶ X) [Etale φ]

#check (AlgebraicGeometry.AlgebraicSpace.isImmersion_pullback_snd i φ :
  IsImmersion (Hom.Conormal.ι i φ))

end

