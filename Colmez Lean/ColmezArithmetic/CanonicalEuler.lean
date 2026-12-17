import ColmezArithmetic.CanonicalInflation
import ColmezArithmetic.SeparationExitAverage

/-!
# Invariance of the Artin coefficients at every prime power

We compare residue fibres using the same p-adic embedding of the larger
field on both sides. The normalized exit counts then give the equality
of the two Frobenius averages, including at ramified primes.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez New Finset
open scoped Classical
namespace Colmez
local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩
variable {E K L : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Field L] [NumberField L] [IsGalois ℚ K] [IsGalois ℚ L]

theorem card_composite_labels (τ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    {s : Finset (E →ₐ[ℚ] K)} {t : Finset (E →ₐ[ℚ] L)}
    (he : ∀ ρ, ρ ∈ s ↔ φ.comp ρ ∈ t) : s.card = t.card := by
  refine card_bij (fun ρ _ => φ.comp ρ) (fun ρ hρ => (he ρ).mp hρ) ?_ ?_
  · intro ρ _ σ _ h
    exact AlgHom.ext fun x => φ.injective (AlgHom.congr_fun h x)
  · intro σ hσ
    obtain ⟨a,rfl⟩ := exists_transport (φ.comp τ) σ
    rw [← comp_restrict_label] at hσ
    exact ⟨restrictAlong φ a • τ, (he _).mpr hσ, comp_restrict_label _ _ _⟩

theorem residueExit_inflation (τ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (ι : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (p : Nat.Primes) (ψ : L →+* PadicAlgCl p.val)
    (h : ℕ) :
    residueExit (splitType (ι.comp φ) Φ) τ p (ψ.comp φ.toRingHom) h =
      residueExit (splitType ι Φ) (φ.comp τ) p ψ h := by
  have he (ρ : E →ₐ[ℚ] K) :
      ρ ∈ residueFiber τ p (ψ.comp φ.toRingHom) h ↔
      φ.comp ρ ∈ residueFiber (φ.comp τ) p ψ h := by
    simp only [residueFiber,mem_filter,mem_univ,true_and,RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_pow, AlgHom.comp_apply]
  unfold residueExit
  rw [card_composite_labels τ φ he]
  congr 2
  refine card_composite_labels τ φ fun ρ => ?_
  rw [mem_filter,mem_filter,he]
  rfl

theorem beta_inflation (τ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (ι : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (p : Nat.Primes) (h : ℕ) :
    (arithmeticData L).beta (splitType ι Φ) (φ.comp τ) p.val h =
      (arithmeticData K).beta (splitType (ι.comp φ) Φ) τ p.val h := by
  rw [← average_localFraction (AlgHom.id ℚ L) _ _ p h, ← average_localFraction φ _ _ p h]
  congr 1
  refine sum_congr rfl fun ψ _ => ?_
  exact (residueExit_inflation τ φ ι Φ p ψ h).symm

theorem marked_coeff_inflation (τ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (ι : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (p : Nat.Primes) (h : ℕ) :
    (arithmeticData L).coeff (marked (splitType ι Φ) (φ.comp τ)) p.val h =
      (arithmeticData K).coeff (marked (splitType (ι.comp φ) Φ) τ) p.val h := by
  have hc {G X : Type} [Group G] [Fintype G] [MulAction G X]
      (D : FrobeniusData G) (S : Set X) (x : X) :
      D.coeff (marked S x) p.val h = 1 - D.beta S x p.val h := by
    exact eq_sub_of_add_eq' (meanExit_complement S x _ _)
  rw [hc, hc, beta_inflation]

def FrobeniusData.coeffLinear {G : Type} [Group G] [Fintype G]
    (D : FrobeniusData G) (p h : ℕ) : Functional G where
  toFun u := D.coeff u p h
  map_add' _ _ := by simp [coeff,inertiaMean,sum_add_distrib,mul_add]
  map_smul' _ _ := by
    simp only [coeff,inertiaMean,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,← mul_sum]
    ring

theorem total_coeff_inflation (ρ : E →ₐ[ℚ] K) (φ : K →ₐ[ℚ] L)
    (ι : L →ₐ[ℚ] ℂ) (Φ : EmbeddingType E) (p : Nat.Primes) (h : ℕ) :
    (arithmeticData L).coeff (total (splitType ι Φ)) p.val h =
      (arithmeticData K).coeff (total (splitType (ι.comp φ) Φ)) p.val h :=
  type_sum_inflation ρ φ ι Φ ((arithmeticData K).coeffLinear p.val h)
    ((arithmeticData L).coeffLinear p.val h) (fun τ _ => marked_coeff_inflation τ φ ι Φ p h)

end Colmez
