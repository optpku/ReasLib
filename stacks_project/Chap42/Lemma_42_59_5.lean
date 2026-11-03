/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap42.Definition_42_59_4
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Flat
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass

open Scheme.Hom Scheme.Hom.VirtualNormalBundle Gysin

/- Lemma 42.59.5: in Situation 42.7.1, if `f : X ⟶ Y` is a local complete intersection
morphism of schemes locally of finite type over `S`, the Gysin map exists for `f`, and `f` is
flat, then the Gysin class of `f` equals the flat-pullback bivariant class of Lemma 42.33.2.
The displayed immersion–smooth factorization witnesses existence of the Gysin map.
Regularity and availability of a normal-sheaf deformation realization are conclusions,
rather than extra hypotheses. Equality of the integer-degree families includes varying
normal ranks and relative dimensions; independence of the realization is supplied by
`gysin_eq_of_factorization`. -/

end AlgebraicGeometry.BivariantClass
