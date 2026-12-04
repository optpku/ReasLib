/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Kummer.Classes
public import ReasLib.AlgebraicGeometry.Scheme.Module.Kummer.Torsor
public import ReasLib.CategoryTheory.Sites.Torsor.Cohomology

/-!
# Kummer data and torsor cohomology

This module brings together the scheme-theoretic Kummer modules and the map from isomorphism
classes of torsors under an abelian sheaf to its first sheaf cohomology group. The Kummer
topologies are fppf and syntomic, as well as étale when the exponent is invertible on the base.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Kummer

variable (S : Scheme.{u}) (n : ℕ) (h_pos : 0 < n)
  (τ : StandardTopology) (hτ : AdmissibleTopology S n τ)
  [HasSheafify (τ.overTopology S) AddCommGrpCat.{u + 1}]
  [HasExt.{u + 1} (Sheaf (τ.overTopology S) AddCommGrpCat.{u + 1})]

end AlgebraicGeometry.Scheme.Modules.Kummer
