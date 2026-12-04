/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.VanishingCycles.Cospecialization
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Specialization.DirectImage
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Derived.Sections

/-!
# Étale cospecialization and stalks

This module re-exports the geometric fibre projection used in cospecialization,
the abelian étale sheaf context for direct image and specialization, and global
sections on the small étale site. The sections API includes the germ map from
sections on a geometric point's spectrum to the stalk at its identity point.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.EtaleVanishingCycles

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Etale.Cohomology

variable {X S : Scheme.{u}} (f : X ⟶ S) (s t : GeometricPoint S)

end AlgebraicGeometry.Scheme.Etale.Cohomology

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
