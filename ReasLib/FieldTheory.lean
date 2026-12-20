/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import ReasLib.FieldTheory.AlgebraicClosure.FiniteField
public import ReasLib.FieldTheory.ArtinSchreier
public import ReasLib.FieldTheory.Complex
public import ReasLib.FieldTheory.Cyclotomic.Prime
public import ReasLib.FieldTheory.Discriminant.Quadratic
public import ReasLib.FieldTheory.Extension.Category
public import ReasLib.FieldTheory.Extension.Degree
public import ReasLib.FieldTheory.Finite.ProfiniteGalois
public import ReasLib.FieldTheory.Frobenius.SeparableRoots
public import ReasLib.CategoryTheory.Action.ModuleCat.OpenStabilizer.DerivedInvariants
public import ReasLib.FieldTheory.Galois.Cohomology.Units
public import ReasLib.Algebra.CentralSimple.BrauerGroup.Group
public import ReasLib.FieldTheory.Galois.Counting
public import ReasLib.FieldTheory.Galois.FixedField
public import ReasLib.RingTheory.Invariant.FixedPoints.Subalgebra
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
public import ReasLib.FieldTheory.Galois.IntegralClosure.InertiaDiagram
public import ReasLib.FieldTheory.Galois.IntegralClosure.SeparableTame
public import ReasLib.FieldTheory.Galois.IntegralClosure.Tower.Inertia
public import ReasLib.FieldTheory.Galois.KrullTopology.Tower
public import ReasLib.FieldTheory.PurelyInseparable.OnePthRoot
public import ReasLib.RingTheory.LocalRing.ResidueField.Cotangent.BaseChange
public import ReasLib.RingTheory.LocalRing.ResidueField.Cotangent.JacobiZariski
public import ReasLib.RingTheory.CohenMacaulay.SerreCondition
public import ReasLib.RingTheory.RingHom.Fiber.Map
public import ReasLib.FieldTheory.IntermediateField.Adjoin.Generators
public import ReasLib.FieldTheory.IntermediateField.Algebraic
public import ReasLib.FieldTheory.IntermediateField.FiniteGeneration
public import ReasLib.FieldTheory.IntermediateField.GeneratorEmbedding
public import ReasLib.FieldTheory.IntermediateField.Generators
public import ReasLib.FieldTheory.IntermediateField.Mapping
public import ReasLib.FieldTheory.IntermediateField.PrimitiveElement
public import ReasLib.FieldTheory.IntermediateField.SeparableTower
public import ReasLib.FieldTheory.Cr
public import ReasLib.FieldTheory.IsAlgClosed.Criteria
public import ReasLib.FieldTheory.IsAlgClosed.Cardinality
public import ReasLib.FieldTheory.IsAlgClosed.Polynomial
public import Mathlib.Algebra.DualNumber
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.BaseChange
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.Ramification
public import ReasLib.RingTheory.Topology.Adic.Continuity
public import Mathlib.RingTheory.AdicCompletion.Topology
public import ReasLib.RingTheory.RingHom.LiftingSquare
public import ReasLib.RingTheory.RingHom.SmallExtension
public import ReasLib.RingTheory.RingHom.SquareZero.Local
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import ReasLib.RingTheory.LocalRing.ResidueField.ClosedFiber
public import ReasLib.RingTheory.RingHom.Fiber.Quotient
public import ReasLib.RingTheory.RegularLocalRing.Parameters
public import ReasLib.RingTheory.Smooth.Adic.PowerSeries
public import ReasLib.RingTheory.Smooth.Adic.RatFuncPowerSeries
import ReasLib.RingTheory.Henselian.StrictHenselian
import ReasLib.RingTheory.Ideal.LocallyNilpotent
import ReasLib.RingTheory.RingHom.Local.Integral
public import ReasLib.FieldTheory.Kummer.FiniteLevel.BaseChange
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.TotalRamification
public import ReasLib.FieldTheory.PurelyInseparable.PowerIntersection
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.FieldRamification
public import ReasLib.FieldTheory.Kummer.Subextension
public import ReasLib.FieldTheory.Minpoly.Charpoly
public import ReasLib.FieldTheory.Minpoly.Norm
public import ReasLib.FieldTheory.Minpoly.ScaleRoots
public import ReasLib.FieldTheory.MvRatFunc.Frobenius
public import ReasLib.FieldTheory.MvRatFunc.Rank
public import ReasLib.FieldTheory.Normal.Adjoin
public import ReasLib.FieldTheory.Normal.Finite
public import ReasLib.FieldTheory.Normal.TensorProduct
public import ReasLib.FieldTheory.Frobenius.Derivation
public import ReasLib.FieldTheory.PBasis.Kaehler
public import ReasLib.FieldTheory.PBasis.MixedPowerSeries
public import ReasLib.FieldTheory.Perfect.Roots
public import ReasLib.FieldTheory.PerfectClosure.Algebra
public import ReasLib.FieldTheory.Polynomial.SeparableDegree
public import ReasLib.FieldTheory.PowerGeneration
public import ReasLib.FieldTheory.PrimeField.PowerCriterion
public import ReasLib.RingTheory.RingHom.Spectrum.PowerRange
public import ReasLib.FieldTheory.PurelyInseparable.HigherTrace
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import ReasLib.FieldTheory.PurelyInseparable.FinitePthRoots
public import ReasLib.FieldTheory.PurelyInseparable.FiniteTower
public import ReasLib.FieldTheory.PurelyInseparable.Lift.Realization
public import ReasLib.FieldTheory.PurelyInseparable.PerfectClosure
public import ReasLib.FieldTheory.PurelyInseparable.Trace
public import ReasLib.FieldTheory.Quadratic.Classification
public import ReasLib.FieldTheory.RatFunc.Degree
public import ReasLib.FieldTheory.RatFunc.FieldExtension
public import ReasLib.FieldTheory.RatFunc.FiniteGeneration
public import ReasLib.FieldTheory.RatFunc.Localization
public import ReasLib.FieldTheory.RatFunc.Powers
public import ReasLib.FieldTheory.References
public import ReasLib.RingTheory.Kaehler.Conormal
public import ReasLib.FieldTheory.Separable.Generated.CharZero
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import ReasLib.RingTheory.Normal.GeometricallyNormal
public import ReasLib.RingTheory.Kaehler.CharP
public import ReasLib.RingTheory.Unramified.TensorSquare
import ReasLib.RingTheory.Etale.Weakly.TensorSquare
public import ReasLib.FieldTheory.Transcendence.FiniteType
public import ReasLib.FieldTheory.SeparableClosure.Map
public import ReasLib.FieldTheory.SeparableDegree.Embeddings
public import ReasLib.FieldTheory.Subfield.RationalPoints
public import ReasLib.FieldTheory.TensorProduct.CommonOverfield
public import ReasLib.FieldTheory.TensorProduct.Separable
public import ReasLib.FieldTheory.TensorProduct.SeparableClosure
public import ReasLib.FieldTheory.Trace.Embeddings
public import ReasLib.FieldTheory.Transcendence.Nonuniqueness
public import ReasLib.FieldTheory.Transcendence.OneVariable

/-!
# Reusable field-theory support

This module collects project-level field-theory constructions whose mathematical ownership is
independent of any numbered textbook chapter.
-/
