/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.CompletedGaloisSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Cohomology
public import ReasLib.RepresentationTheory.Homological.ContCohomology.Abelian

/-!
# Pro-étale and continuous Galois cohomology

This module collects public imports for studying Galois cohomology on the
pro-étale site. These imports cover completed Galois sheaves, the cohomology of
abelian sheaves on the small pro-étale site, and continuous cohomology with
abelian coefficients.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

end AlgebraicGeometry.Scheme.ProEt

end
