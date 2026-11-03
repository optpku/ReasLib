/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap47.Lemma_47_18_1
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.Uniqueness
public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Normalized.Automorphism
public import ReasLib.RingTheory.AdicCompletion.IdealPowerTorsion.Automorphism
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.DerivedCategory

noncomputable section

universe u v

/- Remark 47.18.2 (1): the zeroth local cohomology of a normalized dualizing
complex is an injective hull of the residue field. -/

/- Remark 47.18.2 (2): the local cohomology of a normalized dualizing complex at
the closed point is concentrated in degree zero. -/

/- Remark 47.18.2 (3): normalized dualizing complexes over a Noetherian local
ring are unique up to isomorphism. -/

/- Remark 47.18.2 (4): the automorphism group of a normalized dualizing complex
over `A` is identified by the canonical scalar action with `Aˣ`. -/

/- Remark 47.18.2 (5): any two injective hulls of the residue field of a local
ring are linearly equivalent compatibly with their hull embeddings. -/
section

variable (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
variable {E E' : Type u} [AddCommGroup E] [AddCommGroup E']
variable [Module A E] [Module A E'] [Module.Injective A E] [Module.Injective A E']
variable {ι : IsLocalRing.ResidueField A →ₗ[A] E}
variable {ι' : IsLocalRing.ResidueField A →ₗ[A] E'}

end

/- Remark 47.18.2 (6): the automorphism group of an injective hull of the
residue field is identified by its canonical action with the units of the
maximal-ideal-adic completion of `A`. -/

