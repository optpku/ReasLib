/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Commutative

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Algebra
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Sheafification.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationMonoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import Mathlib.CategoryTheory.GradedObject.Braiding
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.CategoryTheory.Sites.Topos.ModuleAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SpacesAtlasCharts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Sites.LocallyBijective.Inverse
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Tensor.Restriction
public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Inverse

/-!
# Relative projective quadruples over algebraic spaces

A test object of the relative projective functor is a quadruple `(d, f, ℒ, ψ)` consisting
of a positive Veronese degree, a morphism to the base algebraic space, an invertible
module, and a graded algebra map inducing a surjection `f^* 𝒜_d ⟶ ℒ`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The index identity `m * n = m * a * d` when `n = a * d`. -/
private theorem commonMultiple_index (m n a d : ℕ) (hn : n = a * d) : m * n = m * a * d :=
  (congrArg (fun k ↦ m * k) hn).trans (Nat.mul_assoc m a d).symm

/-- The index identity `(m + 1) * a = a + m * a`. -/
private theorem succ_mul_eq_add (m a : ℕ) : (m + 1) * a = a + m * a :=
  (Nat.succ_mul m a).trans (Nat.add_comm (m * a) a)

namespace Quadruple

/-- The structure morphism of a quadruple pushed along `g : Z ⟶ X` is `t ≫ g`. -/
def pushalongMorphism {S : Scheme.{u}} {X : AlgebraicSpace S} {Z : Over S}
    (g : ofOver Z ⟶ X) {T : Over S} (t : ofOver T ⟶ ofOver Z) :
    ofOver T ⟶ X :=
  t ≫ g

/-- `pushalongMorphism g t` is the composite `t ≫ g`. -/
theorem pushalongMorphism_eq {S : Scheme.{u}} {X : AlgebraicSpace S} {Z : Over S}
    (g : ofOver Z ⟶ X) {T : Over S} (t : ofOver T ⟶ ofOver Z) :
    pushalongMorphism g t = t ≫ g :=
  rfl

end Quadruple

end AlgebraicGeometry.AlgebraicSpace.RelativeProj

namespace AlgebraicGeometry.AlgebraicSpace.RelativeProj.DegreePieces

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RelativeProj.DegreePieces
