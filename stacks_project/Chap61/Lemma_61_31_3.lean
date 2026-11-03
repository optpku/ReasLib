/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.ChangeOfUniverse
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Cohomology.ChangeOfUniverse
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Y : BigProetaleSite.{u}}
variable (incl : X.carrier ⥤ Y.carrier) (e : incl ⋙ Y.toScheme ≅ X.toScheme)

/- Lemma 61.31.3. An inclusion of bounded big pro-étale sites induces a retraction
of topoi, globally and over every object of the smaller site. -/

variable (S : X.carrier)

#check (AlgebraicGeometry.BigProetaleSite.inclusionFullyFaithful incl e : incl.FullyFaithful)

-- In particular, terminal objects and pullbacks are preserved.

#check (CategoryTheory.Functor.FullyFaithful.over S incl
    (BigProetaleSite.inclusionFullyFaithful incl e) :
  (Over.post (X := S) incl).FullyFaithful)

