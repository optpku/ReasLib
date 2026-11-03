/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Conormal.OpenRestriction
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive

/-!
# Virtual normal bundles of immersions

A virtual normal bundle consists of a finite locally free module together with a quotient of
its dual onto the conormal sheaf of an immersion. Such data transports across a factorization
as a closed immersion followed by an open immersion.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

namespace VirtualNormalBundle

end VirtualNormalBundle
end AlgebraicGeometry.Scheme.Hom
