/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ComplexShape
open RingedSite.Hom RingedSite.Hom.DerivedAdjunction
open RingedSite.Hom.DerivedBaseChange RingedSite.Hom.ModuleDerived
open RingedSpace.ModuleDerived.Cohomology
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham

/- Lemma 50.3.5 (1): for a proper smooth morphism, every relative differential form has
perfect derived pushforward. -/

/- Lemma 50.3.5 (2): formation of the derived pushforward of a relative differential form
commutes with every cartesian base change. -/

/- Lemma 50.3.5 (3): the derived direct image of the relative de Rham complex is perfect. -/

/- Lemma 50.3.5 (4): formation of the derived direct image of the relative de Rham complex
commutes with every cartesian base change. -/

end AlgebraicGeometry.Scheme.DeRham
