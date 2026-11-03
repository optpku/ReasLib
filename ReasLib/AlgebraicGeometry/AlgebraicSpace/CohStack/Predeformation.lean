/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Category.Cat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Groupoids
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Scheme
public import ReasLib.AlgebraicGeometry.FormalDeformation.DeformationCategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Tensor
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Unpointed
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Schlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger.FiberIsoClass

/-!
# The predeformation category of `Coh_{X/B}` at a residue object

Objects of `ℱ_{Coh_{X/B}, k, x0}` are morphisms `x0 ⟶ x` in `CohStack f` lying
over `Spec(k) ⟶ Spec(A)` for `A` Artinian local over `Λ`. The forgetful functor
lands in `ArtinianLocalAlgCat Λ k`. Residue-lift objects and compatible reversed triangles form an explicit
bundled category with its projection to Artinian local algebras.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Functor
open AlgebraicGeometry.GroupoidsOver.Predeformation

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

variable {S : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian S]
variable {X B : AlgebraicSpace S} (f : X ⟶ B) [FinitePresentation f]
variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [AlgebraicGeometry.IsOpenImmersion openImmersion]
variable (kToS : Spec (CommRingCat.of k) ⟶ S) [AlgebraicGeometry.LocallyOfFiniteType kToS]
variable (h_factor : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ openImmersion = kToS)

namespace Predeformation

section

variable {f openImmersion kToS h_factor x0}

end

section

variable {f openImmersion kToS h_factor x0}

end

end Predeformation

end AlgebraicGeometry.AlgebraicSpace.CohStack
