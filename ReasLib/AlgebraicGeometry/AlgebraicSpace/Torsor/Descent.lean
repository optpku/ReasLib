/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Torsor

/-!
# Descent data for fppf torsors under a group algebraic space

Chosen fibre-product descent data for fppf `G_i`-torsors along an fppf covering
of a scheme, including the canonical datum of a global torsor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits
open GroupAlgebraicSpace

noncomputable section

universe u v

namespace AlgebraicGeometry.GroupAlgebraicSpace.Torsor

variable {S : Scheme.{u}}

variable {I : Type v} (Si : I → Over S)
variable (G : GroupAlgebraicSpace (ofOver (Over.mk (𝟙 S))))

/-- The fibre product `S_i ×_S S_j` as a scheme over `S`. -/
def pair (i j : I) : Over S :=
  Over.mk (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom)

/-- The projection `pr₀ : S_i ×_S S_j ⟶ S_i`. -/
def pr0 (i j : I) : pair Si i j ⟶ Si i :=
  Over.homMk (pullback.fst (Si i).hom (Si j).hom) rfl

/-- The triple fibre product `S_i ×_S S_j ×_S S_k` as
`(S_i ×_S S_j) ×_S S_k` over `S`. -/
def triple (i j k : I) : Over S :=
  Over.mk
    (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom ≫
      (pair Si i j).hom)

/-- The projection `pr₀₁ : S_i ×_S S_j ×_S S_k ⟶ S_i ×_S S_j`. -/
def pr01 (i j k : I) : triple Si i j k ⟶ pair Si i j :=
  Over.homMk
    (pullback.fst (pullback.fst (Si i).hom (Si j).hom ≫ (Si i).hom) (Si k).hom) rfl

namespace DescentDatum

end DescentDatum

end AlgebraicGeometry.GroupAlgebraicSpace.Torsor
