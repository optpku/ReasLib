/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.InfiniteProduct.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.InfiniteProduct.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.InfiniteProduct.PointSpace
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace.InfiniteProduct

universe u

/- Example 65.14.9 (1): the projections `pr_n : A → k` define open immersions `f_n : S ⟶ U`. -/

/- Example 65.14.9 (2): the projections `pr_n : A → k` define closed immersions `f_n : S ⟶ U`. -/
@[stacks 02Z8]
#check
  (AlgebraicGeometry.AlgebraicSpace.InfiniteProduct.instIsClosedImmersion_immersion :
    ∀ (k : Type u) [Field k] (n : ℕ), IsClosedImmersion (immersion k n))

/- Example 65.14.9 (3): the morphism `j : R ⟶ U ×_S U` is an étale equivalence relation. -/

/- Example 65.14.9 (4): the quotient `X = U / R` is the fppf sheaf of the étale equivalence
relation, an algebraic space over `S` via `uliftYoneda`, with section induced by `f_0`. -/

/- Example 65.14.9 (5): if `k` is finite with `q` elements, then every `x : A` satisfies
`x ^ q = x`. -/

/- Example 65.14.9 (6): every residue field of `A` is isomorphic to `k`. -/

/- Example 65.14.9 (7): all points of `U` are closed. -/

/- Example 65.14.9 (8): the topology on `|U|` is not the discrete topology. -/

/- Example 65.14.9 (9): the points `u_n` corresponding to `f_n` are open, hence isolated. -/

/- Example 65.14.9 (10): `|U|` has points other than the open points `u_n`, since `U` is
quasi-compact and the proper finite-support ideal is contained in a maximal ideal. -/

/- Example 65.14.9 (11): every element of `A` is of the form `x = u * e` with `u` a unit and
`e` an idempotent. -/

/- Example 65.14.9 (12): the topology on `|U|` is totally disconnected. -/

/- Example 65.14.9 (13): the set `{u_n}` is dense in `|U|`. -/

/- Example 65.14.9 (14): the map `|U| ⟶ |X|` is surjective and continuous; all open points
`u_n` map to the same point of `|X|`, and no other points are identified. -/

/- Example 65.14.9 (15): `|X|` is irreducible, `x_0` is a generic point of `|X|`, and `x_0` is
the image of a section `S ⟶ X`. -/

