import ColmezArithmetic.GoodActualLaw
import ColmezArithmetic.GoodRadialBound

/-!
# Simultaneous Cartier radii of the integral CM model
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

open Local.Good Local.Fixed Local.Ordinary MvPowerSeries

variable {I : Type} [Fintype I] [DecidableEq I] (e : I ≃ InfinitePlace s.L)

/-- Coordinates of the exponential of the integral CM model in its
chosen smooth chart at the identity. -/
def modelParameters : Parameters I (Fin B.n) p.val :=
  (s.lawExponential M B p ι e (B.C.groupLaw p ι)).parameters

omit [IsGalois ℚ K] in
theorem modelBasisActions (h : B.Eigenchart) :
    s.BasisActions M B p ι e (s.modelParameters M B p ι e) :=
  s.basisActions_of_law M B p ι (B.C.groupLaw p ι) e (fun i =>
    s.lawOperator_of_eigen M B p ι h (RingOfIntegers.basis s.L i))

omit [IsGalois ℚ K] in
theorem modelRamifiedSpans (h : B.Eigenchart) :
    s.RamifiedSpans M B p ι e (s.modelParameters M B p ι e) := by
  let D := s.lawExponential M B p ι e (B.C.groupLaw p ι)
  have hb := s.modelBasisActions M B p ι e h
  have ht := s.tangentChart_of_scheme M B p ι e D.parameters hb D.chart
  have hj := s.integralJacobian_of_tangentChart M B p ι e D.parameters hb ht
  exact s.ramifiedSpans_of_lattice M B p ι e D.parameters D.smooth hb
    (s.frameComparison_of_chart M B p ι e D.parameters hj)

omit [IsGalois ℚ K] in
theorem modelWildParameters (h : B.Eigenchart) :
    s.WildParameters M B p ι e (s.modelParameters M B p ι e) := by
  let D := s.lawExponential M B p ι e (B.C.groupLaw p ι)
  have hb := s.modelBasisActions M B p ι e h
  have hi := s.integerActions_of_basis M B p ι e D.parameters D.smooth hb
  apply s.wildParameters_of_rows M B p ι e D.parameters
  apply s.rowParameters_of_matrices M B p ι e D.parameters D.smooth
  intro i
  obtain ⟨z,ζ,W,L',hz,hz',hζ,hL⟩ := s.modelRamifiedSpans M B p ι e h i
  exact ⟨z,ζ,W,hz,hz',hi.tangent,hζ,s.rowUnit_smooth M B p ι e D.parameters hi i hζ,
    hi.action z,L',hL⟩

omit [IsGalois ℚ K] in
/-- At every rational prime, including the wildly ramified ones, the
multivariate exponential is integral after simultaneous rescaling by
the Cartier radii. This only requires the global CM eigenchart. -/
theorem model_cartier_integral (h : B.Eigenchart) (t : I → ℂ_[p.val])
    (ht : ∀ i, ‖t i‖ = (p.val : ℝ) ^ (-s.radius M B p ι (e i))) :
    ∀ j, Integral (rescale t ((s.modelParameters M B p ι e).u j)) :=
  s.integral_of_wildParameters M B p ι e _
    (s.lawExponential M B p ι e (B.C.groupLaw p ι)).smooth
    (s.modelWildParameters M B p ι e h) t ht

omit [IsGalois ℚ K] in
/-- The coefficient of a multi-index incurs the sum of the individual
Cartier costs, with coordinates counted with multiplicity. -/
theorem model_cartier_bound (h : B.Eigenchart) (j : Fin B.n) (m : I →₀ ℕ) :
    ‖coeff m ((s.modelParameters M B p ι e).u j)‖ ≤
      (p.val : ℝ) ^ (∑ i, s.radius M B p ι (e i) * (m i : ℝ)) := by
  obtain ⟨t,ht⟩ := s.exists_Cartier_scales M B p ι e
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  exact coeff_le_of_radial_integral (ρ := fun i => s.radius M B p ι (e i)) hp ht
    (s.model_cartier_integral M B p ι e h t ht j) m

end Colmez.ChosenBottom.Stage
