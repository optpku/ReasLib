/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.Admissible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.ProperSupport

/-!
# Finite-support and compact-support lower shriek

For a separated locally quasi-finite morphism, zero extension identifies the
finite-support colimit presheaf with the underlying compact-support sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

open FiniteSupport

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

variable [IsSeparated f] [LocallyQuasiFinite f] [LocallyOfFiniteType f]

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private cover and gluing maps.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private zero-extension cocone.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.
set_option backward.privateInPublic true in
/-- The locally closed subset of `X_V` underlying the closed étale support of a
section. -/
private def sectionSupportLocallyClosed
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (V : Y.Etale)
    (σ : F.obj.obj (op ((smallEtalePullback f).obj V))) :
    LocallyCloseds (baseChangeScheme f V) :=
  ⟨(abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ :
      Set (baseChangeScheme f V)),
    (abelianSheafSectionSupport F ((smallEtalePullback f).obj V) σ).isClosed.isLocallyClosed⟩

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private locally closed support view.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private locally closed support view in its statement.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator must expose this private implementation to the public comparison definitions.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private top-open transport and its support proof.

-- Local declaration justification (metaprogramming implementation): Lean's module
-- elaborator requires access to the private top-open transport and its support proof in its statement.

end AlgebraicGeometry.Scheme.Etale

end
