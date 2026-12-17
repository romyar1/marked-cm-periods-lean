import ColmezArithmetic.RankKernelPeriod

/-!
# The two analytic assertions at one stage

The translated Gram estimate is for the actual rational kernel.
The second assertion compares the principal chain on the unscaled
Bessel integral with the upper map. Refining the finite partition
and computing the two volume factors is internal to the proof.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM
open scoped Classical InnerProductSpace
namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (u : s.ScalarAction hx l hc) (ha : ArchSize a.Q x)
    (C : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)

set_option maxHeartbeats 1000000 in
structure KernelPairing where
  Y : s.Lower
  compact : (Y (m x)).IsStd
  F : s.InitialGrading l Y
  η : unitary (𝔸f s.L)
  t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ
  g : GInf s.L (s.initialSign Y)
  X : Type
  [group : NormedAddCommGroup X]
  [inner : InnerProductSpace ℂ X]
  [finite : FiniteDimensional ℂ X]
  T₀ : s.Source hx l hc ≃ₗ[ℂ] X
  w : ℝ
  positive : 0 < w
  gram : MixedGram ((Real.sqrt w : ℂ)⁻¹ • s.kernelMap hx l hc Y ha η F t₀ g T₀) (b a.Q x)
  z : ℂ
  comparison : ∀ φ ∈ s.traceSource hx l hc u,
    s.endpoint hx Y ha compact ((s.triangle Y).principalChain
      (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
      (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)) = z • C φ

attribute [local instance] KernelPairing.group KernelPairing.inner KernelPairing.finite

set_option maxHeartbeats 1000000 in
theorem seesaw_of_pairing (q : s.KernelPairing hx l hc u ha C) : s.Seesaw hx l hc u ha C :=
  s.seesaw_of_kernel hx l hc q.Y ha q.η q.F q.t₀ q.g q.T₀ q.compact
    q.positive q.gram u C q.z q.comparison

end Colmez.ChosenBottom.Stage
