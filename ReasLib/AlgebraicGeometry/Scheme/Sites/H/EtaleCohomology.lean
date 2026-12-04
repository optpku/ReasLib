/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.Presentation
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.EtaleCohomology
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Torsion
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Situation


/-!
# Imports for h and étale cohomology comparisons

This module gathers proper morphisms, presentations of the big h site, and the
imports for comparing fppf and étale cohomology. It also re-exports locally
torsion abelian sheaves and the categorical conditions for comparing sheaf
cohomology across Grothendieck topologies.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u i

namespace AlgebraicGeometry.Scheme.HComparison

end AlgebraicGeometry.Scheme.HComparison

end

end
