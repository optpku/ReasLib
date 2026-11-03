/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Henselian
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.StrictHenselian
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

section

variable {R : Type u} [CommRing R] [StrictHenselianLocalRing R]

/- Lemma 59.55.1 (1): for a strictly henselian local ring, global sections on
the small etale site of its spectrum are an exact functor on abelian sheaves. -/

end

section

variable {R : Type u} [CommRing R] [StrictHenselianLocalRing R]
variable (F : Sheaf (Scheme.smallEtaleTopology (Spec (.of R))) (Type u))

/- Lemma 59.55.1 (2): for a sheaf of sets on the small etale site of the
strictly henselian local scheme `Spec R`, global sections are the stalk at its
closed geometric point. -/

end

section

variable {R : Type u} [CommRing R] [StrictHenselianLocalRing R]
variable [HasSheafify (Scheme.smallEtaleTopology (Spec (.of R))) AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (Scheme.smallEtaleTopology (Spec (.of R))) AddCommGrpCat.{u})]
variable (F : Sheaf (Scheme.smallEtaleTopology (Spec (.of R))) AddCommGrpCat.{u})

/- Lemma 59.55.1 (3): positive-degree etale cohomology of every abelian sheaf
on the spectrum of a strictly henselian local ring vanishes. -/

end

end
