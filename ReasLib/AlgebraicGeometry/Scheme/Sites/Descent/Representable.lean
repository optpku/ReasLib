/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.ChosenPresentation.Standard
public import ReasLib.CategoryTheory.Sites.Descent.Representable

/-!
# Representable descent on chosen big standard sites

This module specializes representable descent to chosen presentations of the big sites for the
standard scheme topologies.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology

universe u v

namespace AlgebraicGeometry.ChosenBigSite

namespace RepresentableDescent

variable (τ : StandardTopology) 

-- Local instance justification (defeq pin): use the stored pullbacks while specializing the generic representable-descent construction.

-- Local instance justification (defeq pin): use named standard-site subcanonicity only within this representable-descent specialization.

end RepresentableDescent

end AlgebraicGeometry.ChosenBigSite
