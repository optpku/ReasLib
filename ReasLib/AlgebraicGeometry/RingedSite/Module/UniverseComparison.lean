/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.UniverseLift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientEquivalence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Module
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.CategoryTheory.Fibered.Presheaf.Sheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.SmallEtale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing

/-!
# Comparison of coefficient presentations on a ringed site

On a fixed Grothendieck site, an isomorphism between two sheaves of rings induces an
equivalence between their categories of sheaves of modules. The functors in the two
directions restrict scalars along the isomorphism and its inverse. This specializes the
coefficient equivalence for equivalent sites to the identity equivalence of the site.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory Opposite
noncomputable section
universe u
namespace SheafOfModules.CoefficientPresentation

/-- An isomorphism of coefficient sheaves on a fixed site induces an equivalence
of module categories by restriction of scalars in both directions. -/
def equivalence {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
    {R T : Sheaf J RingCat.{u + 1}} (φ : R ≅ T) :
    SheafOfModules.{u + 1} R ≌ SheafOfModules.{u + 1} T := by
  let e := (CategoryTheory.Equivalence.refl : C ≌ C)
  -- Local instance justification (defeq pin): the specified site equivalence has exactly the identity base functor.
  letI : e.functor.IsContinuous J J := by
    change (𝟭 C).IsContinuous J J
    infer_instance
  -- Local instance justification (defeq pin): its inverse is the same identity functor on this one site.
  letI : e.inverse.IsContinuous J J := by
    change (𝟭 C).IsContinuous J J
    infer_instance
  exact (SheafOfModules.CoefficientEquivalence.equivalence (J:=J) (K:=J) e φ).symm

end SheafOfModules.CoefficientPresentation

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver

namespace AlgebraicGeometry.GroupoidsOver.ModuleUniverseComparison
variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver.ModuleUniverseComparison

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver

namespace AlgebraicGeometry.AlgebraicSpace.ModuleUniverseComparison
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.ModuleUniverseComparison
