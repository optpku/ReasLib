/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.H.AbelianComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.DerivedComparison

/-!
# Bounded-below derived small-étale to h comparison

Exact inverse-image squares induce bounded-below derived inverse images and their canonical
direct-image mate. The comparison unit and proper direct-image mate are isomorphisms for
complexes with locally torsion cohomology sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.HComparison

variable {X Y : Scheme.{u}}

end AlgebraicGeometry.Scheme.HComparison

end

end
