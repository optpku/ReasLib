/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transport of homogeneous scalar actions

An equivariant map of module degrees pulls back the homogeneous pieces of a graded module.
`DirectSum.Gmodule.reindexSmul` transports the scalar action to this family: a scalar of degree
`i` acting on a vector of reindexed degree `j` produces a vector of degree `i +ᵥ j`.

`DirectSum.Gmodule.ofAddEquivSmul` transports the action along an additive equivalence in each
module degree. Both constructions also give scalar operations on the corresponding sigma types
of homogeneous elements, where each element carries its degree.
-/

@[expose] public section

universe u v w x y z

namespace DirectSum.Gmodule

variable {ι : Type u} {κ : Type v} {κprime : Type w}
variable {A : ι → Type x} {M : κ → Type y} {N : κ → Type z}
variable [AddMonoid ι] [VAdd ι κ] [VAdd ι κprime]
variable [∀ i, AddMonoid (A i)] [∀ j, AddMonoid (M j)] [∀ j, AddMonoid (N j)]
variable [GradedMonoid.GMonoid A]

/-- The homogeneous action transported along an equivariant reindexing of module degrees. -/
@[reducible, stacks 01CV "homogeneous action under equivariant degree reindexing"]
def reindexSmul (e : κprime →[ι] κ) (M : κ → Type y) [∀ j, AddMonoid (M j)]
    [Gmodule A M] {i : ι} {j : κprime} (a : A i) (x : M (e j)) : M (e (i +ᵥ j)) :=
  Eq.mp (congrArg M (e.map_vadd i j).symm)
    (@GradedMonoid.GSMul.smul ι κ A M _ _ i (e j) a x)

/-- The induced scalar operation on the sigma type of reindexed homogeneous pieces. -/
@[reducible, stacks 01CV "total homogeneous action under degree reindexing"]
def reindexTotalSmul (e : κprime →[ι] κ) (M : κ → Type y) [∀ j, AddMonoid (M j)]
    [Gmodule A M] (a : GradedMonoid A)
    (x : GradedMonoid (fun j : κprime ↦ M (e j))) :
    GradedMonoid (fun j : κprime ↦ M (e j)) :=
  ⟨a.1 +ᵥ x.1, reindexSmul e M a.2 x.2⟩

/-- The homogeneous action transported across additive equivalences of all module pieces. -/
@[reducible, stacks 01CV "homogeneous action transported across additive equivalences"]
def ofAddEquivSmul (e : ∀ j, M j ≃+ N j) [Gmodule A M]
    {i : ι} {j : κ} (a : A i) (x : N j) : N (i +ᵥ j) :=
  e (i +ᵥ j) (@GradedMonoid.GSMul.smul ι κ A M _ _ i j a ((e j).symm x))

/-- The induced scalar operation on the sigma type of transported homogeneous pieces. -/
@[reducible, stacks 01CV "total homogeneous action transported across additive equivalences"]
def ofAddEquivTotalSmul (e : ∀ j, M j ≃+ N j) [Gmodule A M]
    (a : GradedMonoid A) (x : GradedMonoid N) : GradedMonoid N :=
  ⟨a.1 +ᵥ x.1, ofAddEquivSmul e a.2 x.2⟩

end DirectSum.Gmodule
