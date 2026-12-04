/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Etale.GaloisSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.EtalePullback
public import ReasLib.RepresentationTheory.Continuous.Quotients

/-!
# Imports for completed Galois sheaves

This module collects public imports for the study of completed Galois sheaves.
They cover the étale stalk functor used in the Galois correspondence, pullback
from the étale site to the pro-étale site, and quotients in continuous
representation theory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

end AlgebraicGeometry.Scheme.ProEt

end
