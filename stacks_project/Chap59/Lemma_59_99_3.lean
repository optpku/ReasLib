/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Module.Derived.Comparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale
open AlgebraicGeometry.Scheme.Etale.SmallToBig
open AlgebraicGeometry.StandardTopology.Big
open RingedSite.Hom.ModuleSections.Underlying

noncomputable section

universe u

/- Lemma 59.99.3 (1): ordinary derived cohomology on the big étale site over `S` agrees with
the cohomology of the identity inverse image on the small étale site. -/

/- Lemma 59.99.3 (2): module-valued derived cohomology on the big étale site agrees with the
cohomology of the identity pullback on the small étale site. -/

/- Lemma 59.99.3 (3): ordinary derived cohomology on `T` agrees with small-site cohomology after
the inverse image associated to `f : T ⟶ S`. -/

/- Lemma 59.99.3 (4): module-valued derived cohomology on `T` agrees with small-site cohomology
after the derived pullback associated to `f : T ⟶ S`. -/

/- Lemma 59.99.3 (5): ordinary derived cohomology on the big site over `S` agrees with cohomology
on the small étale site of `T` after relocalization. -/

/- Lemma 59.99.3 (6): module-valued derived cohomology on the big site over `S` agrees with
cohomology on the small étale site of `T` after relocalization. -/

end

end
