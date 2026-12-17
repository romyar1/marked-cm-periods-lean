import SharedLean.CM.Uniformizer
import ColmezArithmetic.ProjectionNorm
import ColmezArithmetic.NewmanFrobenius

/-!
# The ramification lemma in uniformizer coordinates

We use primes of the global rings of integers and arbitrary integral
uniformizers in the prime and its contraction. The normalization of
the order in the splitting field is the one with v(p) = 1.
-/
noncomputable section
open NumberField SharedLean.CM New.Colmez Finset
open scoped Classical
namespace Colmez
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    {P : Ideal (𝓞 K)}
local notation "G" => (K ≃ₐ[ℚ] K)

def UniformizerAt {R : Type*} [CommRing R] (q : Ideal R) (x : R) : Prop :=
  x ∈ q ∧ x ∉ q ^ 2

/-- The order on nonzero integral arguments, extended by zero at zero. -/
def ordP (P : Ideal (𝓞 K)) (x : 𝓞 K) : ℕ := multiplicity P (Ideal.span {x})

def normalizedOrder (P : Ideal (𝓞 K)) (x : 𝓞 K) : ℚ :=
  (ordP P x : ℚ) / Fintype.card (P.inertia G)

theorem comap_label_ne (hp : Prime P) (τ : E →ₐ[ℚ] K) :
    P.comap (integralLabel τ) ≠ ⊥ := by
  have hx : (P.absNorm : 𝓞 E) ∈ P.comap (integralLabel τ) := by
    rw [Ideal.mem_comap, map_natCast]
    exact Ideal.absNorm_mem P
  intro he
  rw [he, Ideal.mem_bot] at hx
  exact hp.ne_zero (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast hx))

theorem uniformizer_difference (hp : Prime P) (σ τ : 𝓞 E →+* 𝓞 K)
    (hn : P.comap τ ≠ ⊥) (he : ∀ a, σ a - τ a ∈ P)
    {x : 𝓞 E} (hx : UniformizerAt (P.comap τ) x) :
    ordP P (σ x - τ x) = multiplicity P (diffIdeal σ τ) ∧ (σ ≠ τ → σ x ≠ τ x) := by
  have := Ideal.isPrime_of_prime hp
  have := (Ideal.comap_isPrime τ P).isMaximal hn
  have := Ring.HasFiniteQuotients.finiteQuotient hn
  refine ⟨uniformizer_order hn he hx.1 hx.2, ?_⟩
  intro hne h
  apply hne
  apply RingHom.ext
  intro a
  apply sub_eq_zero.mp
  have ha : σ a - τ a ∈ ⨅ n : ℕ, P ^ n := by
    rw [Submodule.mem_iInf]
    intro n
    exact congruent_of_uniformizer hn he hx.1 hx.2 (by rw [h, sub_self]; exact Ideal.zero_mem _) a
  rwa [Ideal.iInf_pow_eq_bot_of_isDomain P (Ideal.isPrime_of_prime hp).ne_top, Ideal.mem_bot] at ha

theorem inertia_uniformizer_order (hp : Prime P) {g : G} (hg : g ∈ P.inertia G)
    {t : 𝓞 K} (ht : UniformizerAt P t) :
    ordP P (g • t - t) = multiplicity P (conjugateDifference g (𝓞 K)) ∧
      (g ≠ 1 → g • t ≠ t) := by
  let _ := integer_aut_faithful K
  have hn : P.comap (RingHom.id (𝓞 K)) ≠ ⊥ := by rw [Ideal.comap_id]; exact hp.ne_zero
  have h := uniformizer_difference hp (integerFamily K g) (RingHom.id (𝓞 K)) hn
    (fun a => hg a) (x := t) (by rwa [Ideal.comap_id])
  exact ⟨h.1, fun hne => h.2 (fun he => hne (actionFamily_injective he))⟩

variable [IsGalois ℚ K]

theorem normalizedOrder_prime {p : ℕ} (hp : p.Prime) (v : PrimeLift K p) :
    normalizedOrder v.ideal (p : 𝓞 K) = 1 := by
  have := v.over
  have := v.prime
  have hi := Nat.prime_iff_prime_int.mp hp
  have hn : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have := (Ideal.isPrime_span_singleton_of_prime hi).isMaximal hn
  have := Ring.HasFiniteQuotients.finiteQuotient hn
  have he : Fintype.card (v.ideal.inertia G) = ordP v.ideal p := by
    rw [← Nat.card_eq_fintype_card, Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}),
      Ideal.ramificationIdxIn_eq_ramificationIdx _ v.ideal G,
      Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) _
        (Ideal.map_ne_bot_of_ne_bot hn), Ideal.map_span, Set.image_singleton,
      map_natCast (algebraMap ℤ (𝓞 K)) p]
    rfl
  rw [normalizedOrder, ← he, div_self (by exact_mod_cast Fintype.card_ne_zero)]

/-- The inertia-fiber identity with any two uniformizers at the chosen
prime and its contraction. In particular every displayed difference is
nonzero when the two labels differ. -/
theorem ramification_uniformizers (hp : Prime P) (τ ρ : E →ₐ[ℚ] K)
    (hne : ρ ≠ τ) (horb : ∃ g ∈ P.inertia G, g • τ = ρ)
    {x : 𝓞 E} (hx : UniformizerAt (P.comap (integralLabel τ)) x)
    {t : 𝓞 K} (ht : UniformizerAt P t) :
    integralLabel ρ x ≠ integralLabel τ x ∧
    (∀ g ∈ P.inertia G, g • τ = ρ → g • t ≠ t) ∧
    (Fintype.card (P.inertia G) : ℚ) * normalizedOrder P (integralLabel ρ x - integralLabel τ x) =
      ∑ g ∈ (P.inertia G : Set G).toFinset with g • τ = ρ,
        (Fintype.card (P.inertia G) : ℚ) * normalizedOrder P (g • t - t) := by
  have he (a : 𝓞 E) : integralLabel ρ a - integralLabel τ a ∈ P := by
    obtain ⟨g, hg, rfl⟩ := horb
    exact hg (integralLabel τ a)
  have hu := uniformizer_difference hp _ _ (comap_label_ne hp τ) he hx
  refine ⟨hu.2 (integralLabel_injective.ne hne), fun g hg h => ?_, ?_⟩
  · exact (inertia_uniformizer_order hp hg ht).2 (fun e => hne (h.symm.trans (by simp [e])))
  · have hc : (Fintype.card (P.inertia G) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [normalizedOrder, mul_div_cancel₀ _ hc, hu.1, inertia_fiber_order hp τ ρ hne,
      Nat.cast_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [(inertia_uniformizer_order hp (Set.mem_toFinset.mp (mem_filter.mp hg).1) ht).1]

end Colmez
