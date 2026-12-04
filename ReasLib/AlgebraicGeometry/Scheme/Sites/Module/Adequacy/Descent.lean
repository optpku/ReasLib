/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Module.Adequacy.AffineEvaluation
public import ReasLib.AlgebraicTopology.Cech.Nerve.Coefficients
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Comparison
public import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Čech descent for adequate module sheaves

This module collects affine evaluation for adequate module sheaves, fppf site
comparison, and the Čech complexes used to express descent. Applying
contravariant coefficients to a Čech nerve yields a cosimplicial object whose
alternating coface maps give the ordinary and augmented cochain complexes.
-/

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry

universe u

namespace SheafOfModules.IsAdequate

variable {S : Scheme.{u}} {τ : StandardTopology}

end SheafOfModules.IsAdequate
