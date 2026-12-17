import ColmezArithmetic.RankKernelPeriod
import ColmezArithmetic.RankKernelIntegral

/-!
# The exact amplitude of a translated stage column

The target translation is the representation of the residue general
linear group on the principal level. The integral formula contains
neither the unknown Gram matrix nor any operator adjoints.
-/

noncomputable section
open New New.Space NumberField SharedLean.CM MeasureTheory Measure
open scoped Classical InnerProductSpace

namespace Colmez.ChosenBottom.Stage
open Scales RankChain RankBessel

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (hx : 8 ≤ x) (l : s.Levels) (hc : D x * A x = T x)
    [WeilData s.L] (Y : s.Lower) (ha : ArchSize a.Q x)
    (η : unitary (𝔸f s.L)) (F : s.InitialGrading l Y)
    (t₀ : (s.Input hx 0 → ℂ) →ₗ[ℂ] ℂ) (g : GInf s.L (s.initialSign Y))
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (T₀ : s.Source hx l hc ≃ₗ[ℂ] X)

abbrev ResidueGroup := GL (InitialRows x) (s.characters hx l hc).𝔪.ResidueRing

def residueAction : Representation ℂ (s.ResidueGroup hx l hc)
    ((s.triangle Y).level (s.characters hx l hc).𝔪 0) :=
  principalAction ((s.triangle Y).space 0 0) (s.characters hx l hc).𝔪 ((s.triangle Y).kernels 0 0 false)

theorem residueAction_inner (k : s.ResidueGroup hx l hc)
    (y z : (s.triangle Y).level (s.characters hx l hc).𝔪 0) :
    ⟪s.residueAction hx l hc Y k y, s.residueAction hx l hc Y k z⟫_ℂ = ⟪y,z⟫_ℂ :=
  principalAction_inner _ _ _ _ y z

def translatedAmplitude (k : s.ResidueGroup hx l hc) (ψ φ : s.Source hx l hc) : ℂ :=
  kernelAmplitude F t₀ (g,1) ((s.triangle Y).kernels 0 0 false) (s.characters hx l hc).𝔪 k
    (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η) ψ.val)
    (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η) φ.val)

set_option maxHeartbeats 1100000 in
theorem translated_pair (k : s.ResidueGroup hx l hc) (ψ φ : s.Source hx l hc) :
    ⟪s.kernelMap hx l hc Y ha η F t₀ g T₀ (T₀ ψ),
      s.residueAction hx l hc Y k (s.kernelMap hx l hc Y ha η F t₀ g T₀ (T₀ φ))⟫_ℂ =
    (s.levelVolume hx l hc : ℂ) * s.translatedAmplitude hx l hc Y η F t₀ g k ψ φ := by
  have : Nonempty (InitialRows x) := initial_rows_nonempty x
  let := s.principal_finite hx l hc Y ha
  rw [s.kernelMap_apply, s.kernelMap_apply]
  exact inner_seriesVector F (stage_string_odd hx) t₀ (g,1) _ (s.initial_cusp hx Y ha)
    (s.characters hx l hc).𝔪 k
    (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η) ψ.val)
    (algFormRep (s.diagram hx).input ((s.diagram hx).sourceTwist 0) (scalarFin (Rows x 0) η) φ.val)

private theorem normalize {v w : ℝ} (hw : 0 < w) (z : ℂ) :
    star ((Real.sqrt w : ℂ)⁻¹) * ((Real.sqrt w : ℂ)⁻¹ * ((v : ℂ) * z)) =
      ((v / w : ℝ) : ℂ) * z := by
  have hs : (Real.sqrt w : ℂ) * Real.sqrt w = (w : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw.le]
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, hs,
    Complex.ofReal_div, div_eq_inv_mul, mul_assoc]

set_option maxHeartbeats 1100000 in
theorem normalized_pair {w : ℝ} (hw : 0 < w) (k : s.ResidueGroup hx l hc) (p q : X) :
    let P := (Real.sqrt w : ℂ)⁻¹ • s.kernelMap hx l hc Y ha η F t₀ g T₀
    ⟪P p, s.residueAction hx l hc Y k (P q)⟫_ℂ =
      ((s.levelVolume hx l hc / w : ℝ) : ℂ) *
        s.translatedAmplitude hx l hc Y η F t₀ g k (T₀.symm p) (T₀.symm q) := by
  obtain ⟨ψ,rfl⟩ := T₀.surjective p
  obtain ⟨φ,rfl⟩ := T₀.surjective q
  intro P
  dsimp only [P]
  rw [T₀.symm_apply_apply, T₀.symm_apply_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    map_smul, inner_smul_left]
  have hn := inner_smul_right (s.kernelMap hx l hc Y ha η F t₀ g T₀ (T₀ ψ))
    (s.residueAction hx l hc Y k (s.kernelMap hx l hc Y ha η F t₀ g T₀ (T₀ φ))) (Real.sqrt w : ℂ)⁻¹
  rw [hn, s.translated_pair hx l hc Y ha η F t₀ g T₀ k ψ φ]
  exact normalize hw _

end Colmez.ChosenBottom.Stage
