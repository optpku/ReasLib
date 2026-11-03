/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Composition

/-!
# Projective schemes with irreducible fibres over the projective line

Constant-dimensional irreducible fibres determine the dimension of a reduced projective
scheme and force each maximal-dimensional component to fill every fibre.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] {X : Scheme.{u}}
  [X.Over (Spec (CommRingCat.of k))] [IsReduced X]
  {f : X ⟶ ProjectiveSpace.scheme k 1}
  (h_projective : ∃ (n : ℕ) (embedding : X ⟶ ProjectiveSpace.scheme k n),
    IsClosedImmersion embedding ∧
      embedding ≫ ProjectiveSpace.toSpec k n = X ↘ Spec (CommRingCat.of k))
  (hf : f ≫ ProjectiveSpace.toSpec k 1 = X ↘ Spec (CommRingCat.of k))
  {d : ℕ} (h_irr : ∀ t, IrreducibleSpace (f.fiber t))
  (h_dim : ∀ t, topologicalKrullDim (f.fiber t) = (d : WithBot ℕ∞))

include h_projective hf h_irr h_dim

section

variable (X0 : irreducibleComponents X)
  (hX0 : topologicalKrullDim (X.irreducibleComponentSubscheme X0) =
    (d + 1 : WithBot ℕ∞))
  (t : ProjectiveSpace.scheme k 1)

include hX0

end

end AlgebraicGeometry.Scheme.Hom
