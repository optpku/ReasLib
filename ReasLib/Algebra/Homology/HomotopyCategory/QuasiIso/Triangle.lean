/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Two-out-of-three for quasi-isomorphisms of distinguished triangles

This leaf isolates the homotopy-category fact used by Mayer--Vietoris arguments.  The
source-facing chapter entry recalls this API; no site, sheaf, or chosen resolution occurs here.
-/

open CategoryTheory CategoryTheory.Pretriangulated
open ComplexShape HomotopyCategory

universe w v u

namespace CategoryTheory.Pretriangulated.TriangleMorphism

variable {𝒜 : Type u} [Category.{v} 𝒜] [Abelian 𝒜] [HasDerivedCategory.{w} 𝒜]

end CategoryTheory.Pretriangulated.TriangleMorphism

end
