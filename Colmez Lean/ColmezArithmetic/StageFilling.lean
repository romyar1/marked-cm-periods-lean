import ColmezArithmetic.RankColumnPairing

/-!
# Comparing single columns of a geometric filling

The second moment on the complement of the Bessel locus is supplied
by the Axiom Math theorem for an admissible filling. The comparison
with the rational kernel is made on a basis, with one common scalar.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical InnerProductSpace
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel RankFilling
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (u : s.ScalarAction hx l hc) (ha : ArchSize a.Q x)
    (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)

set_option maxHeartbeats 1800000 in
structure ColumnPairing where
  Y : s.Lower
  compact : (Y (m x)).IsStd
  F : s.InitialGrading l Y
  η : unitary (𝔸f s.L)
  t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ
  g : GInf s.L (s.initialSign Y)
  shape : Shape
  D₀ : Filling s.L shape
  [admissible : D₀.IsAdmissible]
  loss : D₀.b = (b a.Q x : ℝ)
  σ : D₀.ResidueGL →* s.ResidueGroup hx l hc
  T₀ : s.Source hx l hc ≃ₗ[ℂ] Coordinates D₀
  chart : Chart D₀ ((s.triangle Y).space 0 0) (s.characters hx l hc).𝔪 σ
  d : ℂ
  nonzero : d ≠ 0
  column : s.ColumnExpansion hx l hc Y η F t₀ g D₀ σ T₀ chart d
  z : ℂ
  comparison : ∀ φ ∈ s.traceSource hx l hc u,
    s.endpoint hx Y ha compact ((s.triangle Y).principalChain
      (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
      (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)) = z • C φ

attribute [local instance] ColumnPairing.admissible

set_option maxHeartbeats 1800000 in
def kernelPairing_of_columns (q : s.ColumnPairing hx l hc u ha C) :
    s.KernelPairing hx l hc u ha C :=
  s.pairing_of_columns hx l hc q.Y ha q.η q.F q.t₀ q.g q.D₀ q.σ q.T₀ q.chart
    q.compact q.nonzero q.loss q.column u C q.z q.comparison

end Colmez.ChosenBottom.Stage
