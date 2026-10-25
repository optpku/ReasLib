# Nonconvex subdifferential representation boundary

The source file defines a nonconvex Frechet subdifferential and a sequential limiting subdifferential. The existing convex support set is a different object. The negative quadratic smoke test distinguishes their membership at zero.

The new canonical Frechet definition uses continuous linear functionals and a local epsilon support condition over arbitrary real normed spaces. The vector view is its preimage along toDualMap. This direction needs neither an inverse Riesz map nor completeness. Original quotient/EReal-liminf data remain in the source adapter; equality with the canonical view has a complete proof, including a bottom punctured neighborhood filter.

Do not transport the limiting construction by simply taking the preimage of a dual limiting set in an incomplete inner product space. Dual approximating witnesses need not belong to the range of toDualMap, even when their limit is representable. A source vector witness sequence therefore cannot be recovered from arbitrary dual witnesses. The independent reviewer supplied a counterexample route on finitely supported sequences inside l2; that route has not been formalized and is not claimed as an accepted library theorem.

Future integration must preserve the original vector witness sequence and function-value convergence, or constrain dual witnesses to the Riesz range. A two-way unrestricted Riesz bridge must state the completeness assumption it uses. The foundation batch introduced no limiting definition or equivalence. Subsequent accepted vector-limiting modules keep the original vector witnesses and function-value convergence explicitly; no unrestricted dual-limiting preimage equivalence is claimed.
