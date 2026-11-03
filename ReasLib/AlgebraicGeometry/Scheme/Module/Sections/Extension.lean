/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Topology.Sheaves.Glue

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private cover body to the public extension construction.
set_option backward.privateInPublic true in
/-- The two-open cover consisting of `V` and `W`. -/
private def extensionCover {X : Scheme.{u}} (V W : X.Opens) : Bool → X.Opens
  | true => V
  | false => W

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private covering law to the public extension construction.

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private family body to the public extension construction.
set_option backward.privateInPublic true in
/-- The family formed by a section on `V` and the zero section on `W`. -/
private def extensionFamily {X : Scheme.{u}} {F : X.Modules} {V W : X.Opens}
    (s : Γ(F, V)) : ∀ i, Γ(F, extensionCover V W i)
  | true => s
  | false => 0

-- Local declaration justification (metaprogramming implementation): Lean's module system
-- must expose the private compatibility law to the public extension construction.

-- Local declaration justification (metaprogramming implementation): Lean's exposed public
-- construction needs access to the private cover, local family, and compatibility laws.

end AlgebraicGeometry.Scheme.Modules
