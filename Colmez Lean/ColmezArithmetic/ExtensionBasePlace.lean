/-
The realization of a given prime by a p-adic place is adapted from
Axiom Math, erh-totally-real, revision c578e9b1b80b7d649bde82eb8f0ff02d176ae301,
Apache-2.0, lean/New/Derivatives/Vacuum/IntegralCMStageCyclicLie.lean,
lines 39–61. See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import Lib.General.NumberTheory.TotallyRealBase
import Lib.PadicHodge.PeriodRings.Ainf
import New.Derivatives.Vacuum.ComplexFibreHeight

/-!
# Primes realized at one complex embedding

Choose a p-adic place of the complex numbers above the specified prime
of the field of definition. For that same place, every prime of the
endomorphism field above p occurs via some complex embedding.
-/
noncomputable section
open NumberField New
open scoped Classical
namespace Colmez.Generator
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]

theorem local_embedding {w : FinPlace K} (hw : w ∈ finPlacesAbove K p) :
    ∃ f : K →ₐ[ℚ] PadicAlgCl p, placeOfEmb f.toRingHom = w := by
  have pos : 0 < (Finset.univ.filter fun f : K →ₐ[ℚ] PadicAlgCl p =>
      placeOfEmb f.toRingHom = w).card := by
    rw [card_filter_placeOfEmb_eq_localDeg K hw]
    exact Nat.mul_pos (w.asIdeal.ramificationIdx_pos ℤ) (w.asIdeal.inertiaDeg_pos ℤ)
  obtain ⟨f,hf⟩ := Finset.card_pos.mp pos
  exact ⟨f,(Finset.mem_filter.mp hf).2⟩

theorem place_over (σ : K →+* ℂ) (Q : Ideal (𝓞 K)) [hQ : Q.IsMaximal] (hpQ : (p : 𝓞 K) ∈ Q) :
    ∃ pl : PadicPlace p, ∀ x : 𝓞 K, x ∈ Q ↔ ‖pl.ιₚ (σ x)‖ < 1 := by
  have hQ0 : Q ≠ ⊥ := fun h => by
    rw [h, Ideal.mem_bot] at hpQ
    exact hp.out.ne_zero (by exact_mod_cast hpQ)
  let w : FinPlace K := ⟨Q,hQ.isPrime,hQ0⟩
  have hw : w ∈ finPlacesAbove K p := (mem_finPlacesAbove_iff hp.out).2 hpQ
  obtain ⟨f,hfw⟩ := local_embedding hw
  have : Countable K :=
    Function.Injective.countable (Module.Basis.ofVectorSpace ℚ K).equivFun.injective
  obtain ⟨iso,hiso⟩ := New.exists_ringEquiv_extend New.mk_complex_eq_mk_padicAlgCl
    σ f.toRingHom σ.injective f.injective
  refine ⟨⟨(algebraMap (PadicAlgCl p) ℂ_[p]).comp iso.toRingHom⟩,fun x => ?_⟩
  have h1 : iso (σ x) = f (x : K) := hiso (x : K)
  change x ∈ w.asIdeal ↔ ‖algebraMap (PadicAlgCl p) ℂ_[p] (iso (σ x))‖ < 1
  rw [h1,← hfw,mem_placeOfEmb,norm_algebraMap']
  rfl

theorem embedding_over [PadicPlace p] {w : FinPlace K} (hw : w ∈ finPlacesAbove K p) :
    ∃ τ : K →+* ℂ, placeOfEmb (ιₚ.comp τ) = w := by
  obtain ⟨f,hf⟩ := local_embedding hw
  let u : (K →ₐ[ℚ] ℂ) → K →ₐ[ℚ] ℂ_[p] := fun τ => ιₚ.toRatAlgHom.comp τ
  have inj : Function.Injective u :=
    fun _ _ he => AlgHom.ext fun z => ιₚ.injective (DFunLike.congr_fun he z)
  have surj := ((Fintype.bijective_iff_injective_and_card u).mpr
    ⟨inj,by rw [AlgHom.card,AlgHom.card]⟩).2
  obtain ⟨τ,hτ⟩ := surj ((algebraMap (PadicAlgCl p) ℂ_[p]).toRatAlgHom.comp f)
  refine ⟨τ.toRingHom,Eq.trans ?_ hf⟩
  ext x
  have he : ιₚ (τ x) = algebraMap (PadicAlgCl p) ℂ_[p] (f x) := DFunLike.congr_fun hτ _
  rw [mem_placeOfEmb,mem_placeOfEmb]
  change ‖ιₚ (τ x)‖ < 1 ↔ ‖f x‖ < 1
  rw [he,norm_algebraMap']

end Colmez.Generator
