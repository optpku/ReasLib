/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.ULift
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
open DifferentialGeometry.Topology (integralSingularCoefficients)

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped Simplicial

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

def integralChainsFunctor : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integralSingularCoefficients

def integralHomologyFunctor (n : ℕ) : TopCat.{u} ⥤ ModuleCat.{u} ℤ :=
  (singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj integralSingularCoefficients

variable (X : Type u) [TopologicalSpace X]

abbrev IntegralChains := integralChainsFunctor.obj (TopCat.of X)

abbrev IntegralHomology (n : ℕ) := (integralHomologyFunctor n).obj (TopCat.of X)

variable {X} {Y : Type u} [TopologicalSpace Y]

def integralHomologyMap (n : ℕ) (f : C(X, Y)) :
    IntegralHomology X n ⟶ IntegralHomology Y n :=
  (integralHomologyFunctor n).map (TopCat.ofHom f)

def singularSimplexChain {n : ℕ} (f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    integralSingularCoefficients ⟶ (IntegralChains X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    ((TopCat.toSSetObjEquiv (TopCat.of X) (.op ⦋n⦌)).symm f)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
