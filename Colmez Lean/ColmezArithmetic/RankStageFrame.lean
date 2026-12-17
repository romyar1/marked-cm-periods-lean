import ColmezArithmetic.RankFillingFrame
import ColmezArithmetic.RankFillingIdeal
import ColmezArithmetic.RankColumnPairing

/-!
# The stage shape and residue action

The grading orders the initial rows. The two auxiliary primes
determine the principal modulus after choosing the halves on which
the branch generator vanishes. The resulting chart uses the same
reduction map as the principal-level rank argument.

The ordering of the hyperbolic pairs adapts Axiom Math,
`New/UpperBound/Objects/Rows.lean`, lines 45–54 at revision c578e9b1,
under Apache 2.0. See `third_party/erh-totally-real`.
-/
noncomputable section
open New New.Space NumberField SharedLean.CM MeasureTheory Measure
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel

private def stringIndex (𝔰 : Shape) : 𝔰.κ ⊕ Fin (2 * 𝔰.ϱ + 1) ≃ 𝔰.BesselIndex :=
  Equiv.symm <|
    Equiv.ofBijective
      (Sum.elim (fun i ↦ Sum.inr ⟨i, by grind⟩)
        (Sum.elim (Sum.elim Sum.inl fun _ ↦ Sum.inr ⟨𝔰.ϱ, by grind⟩) fun i ↦
          Sum.inr ⟨2 * 𝔰.ϱ - i, by grind⟩)) <| by
      simp [↓Fintype.bijective_iff_injective_and_card, Function.Injective]
      grind

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (Y : s.Lower) (ha : ArchSize a.Q x)
    (η : unitary (𝔸f s.L)) (F : s.InitialGrading l Y)
    (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ) (g : GInf s.L (s.initialSign Y))
open RankFilling

omit [WeilData s.L] in
def initialShape : Shape where
  ϱ := (m x - 1) / 2
  κ := Rows x 0
  k₀ := s.distinguishedRow hx 0

omit [WeilData s.L] in
theorem initial_shape_length : 2 * (s.initialShape hx).ϱ + 1 = m x - 1 := by
  have ho := Nat.odd_iff.mp (stage_string_odd hx)
  change 2 * ((m x - 1) / 2) + 1 = _
  omega


def initialIndex : (s.initialShape hx).BesselIndex ≃ InitialRows x :=
  (stringIndex (s.initialShape hx)).symm.trans <|
    (Equiv.sumCongr (Equiv.refl (Rows x 0)) (finCongr (s.initial_shape_length hx))).trans
      F.indexEquiv

variable (D₀ : Filling s.L (s.initialShape hx)) [D₀.IsAdmissible]
    (hM : D₀.M = l.p₀ * l.p₁)
    (hv : ∀ p : Places D₀, (s.branch hx l hc).aux ∈ (place D₀ p).asIdeal)

omit [D₀.IsAdmissible] in
def initialResidue (hM : D₀.M = l.p₀ * l.p₁)
    (hv : ∀ p : Places D₀, (s.branch hx l hc).aux ∈ (place D₀ p).asIdeal) :
    D₀.ResidueGL ≃* s.ResidueGroup hx l hc :=
  residueEquiv (s.filling_ideal hx l hc D₀ hM hv) (s.initialIndex hx l Y F)

omit [D₀.IsAdmissible] [WeilData s.L] in
include hM hv in
theorem initial_principal_eq :
    s.initialJ hx l hc = levelOf (place D₀) ⊥ :=
  principal_eq (s.filling_ideal hx l hc D₀ hM hv)

variable (B : RankFilling.Frame D₀ ((s.triangle Y).space 0 0) (s.initialIndex hx l Y F))
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] Coordinates D₀) {d : ℂ}

set_option maxHeartbeats 1600000 in
def pairing_of_frame (hM : D₀.M = l.p₀ * l.p₁)
    (hv : ∀ p : Places D₀, (s.branch hx l hc).aux ∈ (place D₀ p).asIdeal)
    (compact : (Y (m x)).IsStd) (hd : d ≠ 0) (hb : D₀.b = (b a.Q x : ℝ))
    (h : s.ColumnExpansion hx l hc Y η F t₀ g D₀
      (s.initialResidue hx l hc Y F D₀ hM hv).toMonoidHom T₀
      (B.chart (s.filling_ideal hx l hc D₀ hM hv)) d)
    (u : s.ScalarAction hx l hc) (A₀ : s.Source hx l hc →ₗ[ℂ] s.outputSpace hx)
    (z : ℂ) (hz : ∀ φ ∈ s.traceSource hx l hc u,
      s.endpoint hx Y ha compact ((s.triangle Y).principalChain
        (s.characters hx l hc).u (o a.Q x) (R x ^ 8)
        (s.lowerPeriod hx l hc Y ha F t₀ (g,1) φ)) = z • A₀ φ) :
    s.KernelPairing hx l hc u ha A₀ :=
  s.pairing_of_columns hx l hc Y ha η F t₀ g D₀
    (s.initialResidue hx l hc Y F D₀ hM hv).toMonoidHom T₀
    (B.chart (s.filling_ideal hx l hc D₀ hM hv)) compact hd hb h u A₀ z hz

end Colmez.ChosenBottom.Stage
