/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Residue
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Reindex.Functor
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber
public import Mathlib.LinearAlgebra.Dimension.Free
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroFunctor
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.CategoryTheory.Cofibered.InGroupoids
public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Scheme
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.DualNumber
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Artinian.Local
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Noetherian.Objects

/-!
# Tangent spaces of Type-valued functors on locally Noetherian schemes

A Type-valued functor on locally Noetherian schemes over `S` restricts along
`specOver` to a functor on `ArtinianLocalAlgCat`. Pointing at a finite-type
field point `x0` produces a predeformation functor whose tangent space is
`TF_{k, x0}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TypeCat
open AlgebraicGeometry.GroupoidsOver.Predeformation
open ArtinianLocalAlgCat
open CategoryTheory.Functor

noncomputable section

universe u v

namespace AlgebraicGeometry.Scheme.Over

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- Spectra of Artinian local algebras, viewed over `S` through the chosen affine
open, are locally Noetherian. -/
instance instIsLocallyNoetherian_specOver
    (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
    (A : ArtinianLocalAlgCat Λ k) :
    IsLocallyNoetherian (specOver openImmersion A).left := by
  change IsLocallyNoetherian (Spec (CommRingCat.of A.carrier))
  infer_instance

/-- The spectrum of a finite-type field over `S` is locally Noetherian. -/
instance instIsLocallyNoetherian_specField
    (f : Spec (CommRingCat.of k) ⟶ S) :
    IsLocallyNoetherian (Over.mk f).left := by
  change IsLocallyNoetherian (Spec (CommRingCat.of k))
  infer_instance

variable (F : (locallyNoetherian S).FullSubcategoryᵒᵖ ⥤ Type v)
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (kToS : Spec (CommRingCat.of k) ⟶ S) [LocallyOfFiniteType kToS]
variable (h_factor : Spec.map (CommRingCat.ofHom (algebraMap Λ k)) ≫ openImmersion = kToS)
variable (x0 : F.obj (op (asLocallyNoetherian (Over.mk kToS))))

end AlgebraicGeometry.Scheme.Over
