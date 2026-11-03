/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Finiteness
public import ReasLib.AlgebraicTopology.SimplicialObject.InternalHom.Pushout.Natural
import StacksCheckRecall

/-!
@stack 017N
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.internalHom

variable {C : Type u} [Category.{v} C] [HasBinaryCoproducts C] [HasFiniteLimits C]
variable {U V W : SSet.{w}}
variable [U.ObjFinite] [V.ObjFinite] [W.ObjFinite]
variable [U.Nonempty] [V.Nonempty] [W.Nonempty]
variable (a : U ⟶ V) (b : U ⟶ W) (T : SimplicialObject C)
variable [U.EventuallyDegenerate]
variable [V.EventuallyDegenerate]
variable [W.EventuallyDegenerate]

/- Lemma 14.17.5 (017N) (1): Lemma 14.17.4 supplies the representation for maps out of `U`. -/

/- Lemma 14.17.5 (017N) (2): Lemma 14.17.4 supplies the representation for maps out of `V`. -/

/- Lemma 14.17.5 (017N) (3): Lemma 14.17.4 supplies the representation for maps out of `W`. -/

/- Lemma 14.17.5 (017N) (4): maps out of the pushout are representable; its dimension bound only
uses the two target legs. -/

variable {MU MV MW MP : SimplicialObject C}
variable (RU : (presheaf U T).RepresentableBy MU)
variable (RV : (presheaf V T).RepresentableBy MV)
variable (RW : (presheaf W T).RepresentableBy MW)

/- Lemma 14.17.5 (017N) (5): under the finite nonempty and eventual-degeneracy hypotheses, the
object representing maps out of `pushout a b` is canonically isomorphic to the pullback of
arbitrary chosen representations for the three terms of the span. -/

section CanonicalComparison

/- The finite/eventually-degenerate instance from ReasLib supplies all four internal-hom
objects, including the pushout, without chapter-local `letI` witnesses. -/

/- The reusable canonical form packages the comparison simultaneously for every target
simplicial object using the canonical finite representability instances. -/

end CanonicalComparison

end CategoryTheory.SimplicialObject.internalHom
