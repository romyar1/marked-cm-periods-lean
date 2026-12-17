import SharedLean.Artin.Conjugate
import SharedLean.Artin.Continuation
import SharedLean.Artin.PowerSum
import SharedLean.Artin.PrimeTower
import SharedLean.Artin.ResidueTrace
import SharedLean.Artin.Theta
import SharedLean.CM.Average
import SharedLean.CM.BalancedClearer
import SharedLean.CM.BettiLattice
import SharedLean.CM.CyclicAction
import SharedLean.CM.DVRNorm
import SharedLean.CM.DifferentSum
import SharedLean.CM.Discriminant
import SharedLean.CM.Galois
import SharedLean.CM.IdealGenerator
import SharedLean.CM.IdealNorm
import SharedLean.CM.Inflation
import SharedLean.CM.InvertibleLine
import SharedLean.CM.LocalGenerator
import SharedLean.CM.LogNorm
import SharedLean.CM.Overlap
import SharedLean.CM.PrimePowers
import SharedLean.CM.ProjectiveDual
import SharedLean.CM.Ramification
import SharedLean.CM.Reduction
import SharedLean.CM.Saturated
import SharedLean.CM.SaturatedLine
import SharedLean.CM.TraceAxis
import SharedLean.CM.TraceGenerator
import SharedLean.CM.TracePeriods
import SharedLean.CM.Types
import SharedLean.CM.Uniformizer
import SharedLean.CM.WeightedBreaks
import SharedLean.LinearTrace.Gram
import SharedLean.CM.IdealDual
import SharedLean.CM.PeriodIdeal
import SharedLean.CM.PeriodInclusion
import SharedLean.CM.DiagonalLattice
import SharedLean.CM.PrimitiveVectors
import SharedLean.ProductSpan
import SharedLean.LatticeProduct
import SharedLean.ScalarRelations
import SharedLean.IntegralRelations
import SharedLean.CM.CommonField
import SharedLean.CM.CommonEmbeddings
import SharedLean.CM.ScalarDescent
import SharedLean.CM.PeriodModule
import SharedLean.CM.PeriodLinear
import SharedLean.CM.PeriodSpan
import SharedLean.CM.PeriodSplitting
import SharedLean.CM.PeriodAdjoint
import SharedLean.CM.PairedMarks
import SharedLean.CM.TwoHosts
import SharedLean.CM.TwoHostsInflation
import SharedLean.CM.KrullRestriction
import SharedLean.CM.MarkedSquares
import SharedLean.CM.SplitComparison
import SharedLean.CM.SplitPeriods
import SharedLean.DirectedFactor
import SharedLean.FiniteInterpolation
import SharedLean.FunctionSubspace
import SharedLean.TensorLine

/-!
# CM periods

Reusable results on CM types and averages, the different, integral
and Betti lattices, ramification, residue powers, Artin continuation,
Mellin transforms, Gram estimates, finite interpolation, and split
comparison maps. This entry point only needs
Mathlib. Each module can also be imported separately.
-/
