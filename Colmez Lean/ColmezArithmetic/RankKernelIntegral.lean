import ColmezArithmetic.RankBesselSeries
import ColmezArithmetic.RankPrincipalAction

/-!
# The Petersson coefficient as a double Bessel integral

For a residue translation, insert the rational kernel expansion
under the weak Bessel pairing. This gives the exact coefficient for
the pointwise kernel map. Both integrals are absolutely convergent.
-/

noncomputable section
open New New.Space New.Grading NumberField MeasureTheory Fintype
open scoped Classical InnerProductSpace ComplexConjugate

namespace Colmez.RankChain
variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype X] [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε}
    (Y : Grading V N X s) (hs : Odd s) {κ : InfinitePlace E → ℕ → ℕ} {e : InfinitePlace E → ℤ}
    (t : (WeylIndex X κ → ℂ) →ₗ[ℂ] ℂ) (g : G E ε)
    (a : GInf E ε → ℂ) (ha : IsCuspKernel (13 * card ι ^ 3) a)
    (J : Subgroup (Gf E ι)) [IsLevel J]

include hs ha in
set_option maxHeartbeats 900000 in
theorem besselSeries_integrable (φ : AlgForm X κ e) (z : G E ε) :
    Integrable (fun r : Y.besselGroup ↦
      Y.sourceFn t φ r * rationalKernel a J V (r.val * g) z) Y.besselMeasure := by
  have : Module.Finite ℂ (levelSpace (V.formRep a) J) := V.finite_levelSpace ha ⟨J,IsLevel.isOpen⟩
  let b := stdOrthonormalBasis ℂ (levelSpace (V.formRep a) J)
  let I := Fin (Module.finrank ℂ (levelSpace (V.formRep a) J))
  have hi (i : I) : Integrable (fun r : Y.besselGroup ↦ Y.sourceFn t φ r *
      star ((b i).val (r.val * g))) Y.besselMeasure :=
    bessel_integrable Y g (W := Y.sourceFn t φ) (y := star (b i).val.val)
      (Y.isEquivariant_sourceFn hs t φ) (b i).val.2.toIsAutomorphic.conj
  have hint := (integrable_finsetSum (Finset.univ : Finset I)
    (fun i _ ↦ (hi i).mul_const ((b i).val z))).const_mul (volume.real (J : Set (Gf E ι)) : ℂ)
  refine hint.congr (.of_forall fun r ↦ ?_)
  simp only [rationalKernel_eq_sum a J ha b, spectralKernel, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _

variable (𝔪 : Modulus E) (k : GL ι 𝔪.ResidueRing)

def kernelAmplitude (ψ φ : AlgForm X κ e) : ℂ :=
  ∫ r : Y.besselGroup, star (Y.sourceFn t ψ r) *
    besselSeries Y t g a (𝔪.levelOfSubgroup ⊥) φ
      (r.val * g * (1,(New.Rows.liftMod k).val)) ∂Y.besselMeasure

variable [FiniteDimensional ℂ (principalForms V 𝔪 a)]

def seriesVector (φ : AlgForm X κ e) : principalForms V 𝔪 a :=
  (volume.real (𝔪.levelOfSubgroup (n := ι) ⊥ : Set (Gf E ι)) : ℂ) •
    period Y hs t g a (𝔪.levelOfSubgroup ⊥) φ

include ha in
theorem seriesVector_apply (φ : AlgForm X κ e) (z : G E ε) :
    (seriesVector Y hs t g a 𝔪 φ).val z =
      besselSeries Y t g a (𝔪.levelOfSubgroup ⊥) φ z :=
  (besselSeries_eq Y hs t g a _ ha φ z).symm

include hs ha in
set_option maxHeartbeats 1000000 in
theorem kernelAmplitude_integrable (ψ φ : AlgForm X κ e) :
    Integrable (fun r : Y.besselGroup ↦ star (Y.sourceFn t ψ r) *
      besselSeries Y t g a (𝔪.levelOfSubgroup ⊥) φ
        (r.val * g * (1,(New.Rows.liftMod k).val))) Y.besselMeasure := by
  let y := principalAction V 𝔪 a k (seriesVector Y hs t g a 𝔪 φ)
  have h := bessel_integrable Y g (W := Y.sourceFn t ψ) (y := star y.val.val)
    (Y.isEquivariant_sourceFn hs t ψ) y.val.2.toIsAutomorphic.conj
  refine ((starL' ℝ).integrable_comp_iff.2 h).congr (.of_forall fun r ↦ ?_)
  simp only [y, starL'_apply, Pi.star_apply, star_mul', star_star, principalAction_apply,
    seriesVector_apply Y hs t g a ha 𝔪]

include ha in
set_option maxHeartbeats 950000 in
theorem inner_seriesVector (ψ φ : AlgForm X κ e) :
    ⟪seriesVector Y hs t g a 𝔪 ψ,
      principalAction V 𝔪 a k (seriesVector Y hs t g a 𝔪 φ)⟫_ℂ =
    (volume.real (𝔪.levelOfSubgroup (n := ι) ⊥ : Set (Gf E ι)) : ℂ) *
      kernelAmplitude Y t g a 𝔪 k ψ φ := by
  let y := principalAction V 𝔪 a k (seriesVector Y hs t g a 𝔪 φ)
  let v := volume.real (𝔪.levelOfSubgroup (n := ι) ⊥ : Set (Gf E ι))
  change ⟪(v : ℂ) • period Y hs t g a (𝔪.levelOfSubgroup ⊥) ψ, y⟫_ℂ = _
  rw [← inner_conj_symm ((v : ℂ) • period Y hs t g a (𝔪.levelOfSubgroup ⊥) ψ) y,
    inner_smul_right y (period Y hs t g a (𝔪.levelOfSubgroup ⊥) ψ) (v : ℂ),
    period_pair Y hs t g a (𝔪.levelOfSubgroup ⊥) ψ y, map_mul,
    Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  simp only [y, map_mul, Complex.star_def, Complex.conj_conj, principalAction_apply,
    seriesVector_apply Y hs t g a ha 𝔪]

end Colmez.RankChain
