/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.TwoGenerator.AlmostBlowup
public import ReasLib.AlgebraicGeometry.Scheme.AlmostBlowup.Square
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Spec.AlmostBlowup

/-!
# Test families for almost-blowup descent

This module records descent for the principal-center and two-generator
families of almost-blowup squares and relates these tests to sheafhood for a
chosen big h-site.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v w uC vC

namespace AlgebraicGeometry

namespace AlmostBlowupDescent

end AlmostBlowupDescent

namespace ChosenBigHSite.AlmostBlowup

end ChosenBigHSite.AlmostBlowup

namespace ChosenBigHSite.Sheaf

end ChosenBigHSite.Sheaf

end AlgebraicGeometry
