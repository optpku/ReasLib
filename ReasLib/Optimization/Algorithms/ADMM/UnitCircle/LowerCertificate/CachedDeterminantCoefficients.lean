module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.DeterminantPowerCoefficients
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.LowerCertificate.CoefficientCache

@[expose] public section

namespace ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial

open scoped BigOperators

/-- Compute the weighted first-kind Chebyshev coefficient at index `j` using the
two-level cache through degree 512. The degree and parity guards skip zero
terms, and each cached lookup agrees with the corresponding zero-default list entry. -/
def cachedChebCoefficient (c : Fin 513 → ℤ) (j : ℕ) : ℤ :=
  ∑ k : Fin 513, if j ≤ (k : ℕ) ∧ (k : ℕ) % 2 = j % 2 then
    c k * CoefficientCache.coefficient k j else 0

/-- The two-level cache and the sparse list-row cache give the same coefficient
for every integer weight function `c` and natural index `j`. -/
theorem cachedChebCoefficient_eq (c : Fin 513 → ℤ) (j : ℕ) :
    cachedChebCoefficient c j =
      sparseChebCoefficient FirstKind512.tree.get 512 c j := by
  apply Finset.sum_congr rfl
  intro k _
  rw [CoefficientCache.coefficient_correct]

/-- Power coefficient at index `j` of the start determinant’s weighted Chebyshev
expansion, computed with the two-level cache. -/
def startCachedLeftCoefficient (j : ℕ) : ℤ :=
  cachedChebCoefficient startChebWeight j

/-- Power coefficient at index `j` of the lower determinant’s weighted Chebyshev
expansion, computed with the two-level cache. -/
def lowerCachedLeftCoefficient (j : ℕ) : ℤ :=
  cachedChebCoefficient lowerChebWeight j

/-- At every index `j`, the two-level cache gives the direct power coefficient
of the start determinant’s weighted Chebyshev expansion. -/
theorem startCachedLeftCoefficient_eq (j : ℕ) :
    startCachedLeftCoefficient j = startLeftCoefficient j := by
  rw [startCachedLeftCoefficient, cachedChebCoefficient_eq]
  exact startSparseLeftCoefficient_eq j

/-- At every index `j`, the two-level cache gives the direct power coefficient
of the lower determinant’s weighted Chebyshev expansion. -/
theorem lowerCachedLeftCoefficient_eq (j : ℕ) :
    lowerCachedLeftCoefficient j = lowerLeftCoefficient j := by
  rw [lowerCachedLeftCoefficient, cachedChebCoefficient_eq]
  exact lowerSparseLeftCoefficient_eq j

end ADMM.UnitCircle.LowerCertificate.DeterminantPolynomial
