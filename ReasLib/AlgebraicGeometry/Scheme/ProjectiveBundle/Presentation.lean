/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.DegreeOne
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SymmetricPower.Graded
public import ReasLib.AlgebraicGeometry.Scheme.Module.InvertibleQuotient.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.ProjectiveBundle.Lift
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.DegreeOneQuotient

/-!
# Symmetric presentations of projective bundles

A symmetric presentation identifies a relative projective spectrum with the
graded symmetric algebra and supplies an explicit degree-one twist
presentation.  The tautological invertible quotient is derived from that data.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProjectiveBundle

variable {X P : Scheme.{u}} {ℰ : X.Modules} [ℰ.IsQuasicoherent]

namespace SymmetricPresentation

end SymmetricPresentation

end AlgebraicGeometry.Scheme.ProjectiveBundle
