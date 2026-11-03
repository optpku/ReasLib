/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Smooth.Basic
public import ReasLib.RingTheory.Smooth.Lifting
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ClassGroup
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Hyperelliptic
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

universe u

section
variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/- Exercise 111.61.1 (Definitions) (1): a smooth algebra over `k` is a commutative `k`-algebra
which is formally smooth and of finite presentation. -/

#check (Algebra.Smooth k A : Prop)

#check (Algebra.FormallySmooth k A : Prop)

#check (Algebra.FinitePresentation k A : Prop)

#check Algebra.smooth_iff

end

section
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] 

/- Exercise 111.61.1 (Definitions) (2): the degree of an invertible `𝒪_X`-module `L` on a
projective curve `X` is `χ(X, L) - χ(X, 𝒪_X)`. The canonical definition applies to proper
curves, and hence to the projective curves in the exercise. -/

end

section
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] 

/- Exercise 111.61.1 (Definitions) (3): the genus of a projective curve `X` over `k` is
`dim_k H¹(X, 𝒪_X)`. -/

end

section
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] 

/- Exercise 111.61.1 (Definitions) (4): the Weil divisor class group of the projective curve
`X` is `Div(X.left) ⧸ Prin(X.left)`. -/

end

section
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (X : SchemeOverField k) [Curve X] 

/- Exercise 111.61.1 (Definitions) (5): a proper curve `X` is hyperelliptic when it admits a
linear series of degree `2` and dimension `1` (a `g¹₂`). -/

end

section

variable {k : Type u} [Field k] [IsAlgClosed k]
variable (S : SchemeOverField k)  [Smooth S.hom] [IsIntegral S.left]

/- Exercise 111.61.1 (Definitions) (6): for two integral curves `C`, `D` on an integral
smooth projective surface `S` over `k`, the intersection number `C · D` is the intersection
coefficient on `D` of the line bundle associated to `C`. -/

end
