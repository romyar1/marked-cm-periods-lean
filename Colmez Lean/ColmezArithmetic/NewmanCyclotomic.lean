import ColmezArithmetic.NewmanFrobenius
import Colmez.ThinChain

/-!
# The cyclotomic exclusion with actual arithmetic Frobenius

At primes not dividing the order of the label, the whole Frobenius
coset has the same action on that label. Thus the exclusion in §3
applies to every conjugate of the coset, including at primes ramified
elsewhere in the auxiliary field.
-/

noncomputable section
open NumberField SharedLean.CM
open scoped Classical
namespace Colmez
variable {K : Type*} [Field K] [NumberField K] {p m : ℕ} (v : PrimeLift K p)

private theorem arithFrob_root {P : Ideal (𝓞 K)} (hover : P.LiesOver (Ideal.span {(p : ℤ)}))
    (σ : K ≃ₐ[ℚ] K) (hσ : IsArithFrobAt ℤ σ P)
    {ζ : K} (hm : 0 < m) (hz : IsPrimitiveRoot ζ m) (hg : ¬ p ∣ m) : σ ζ = ζ ^ p := by
  let z : 𝓞 K := ⟨ζ, hz.isIntegral hm⟩
  have hz' : z ^ m = 1 := by
    apply Subtype.ext
    exact hz.pow_eq_one
  have hmem : (m : 𝓞 K) ∉ P := by
    have h : (m : ℤ) ∉ P.under ℤ := by
      rw [← hover.over, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
      exact hg
    simpa [Ideal.mem_under] using h
  have hc : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [← hover.over, ← Ideal.absNorm_eq_natCard, Ideal.absNorm_span_natCast]
    simp
  have he := hσ.apply_of_pow_eq_one hz' hmem
  rw [hc] at he
  exact congrArg (fun x : 𝓞 K => (x : K)) he

theorem PrimeLift.frob_root {ζ : K} (hm : 0 < m) (hz : IsPrimitiveRoot ζ m)
    (hg : ¬ p ∣ m) : v.frob ζ = ζ ^ p :=
  arithFrob_root v.over v.frob v.arith hm hz hg

theorem PrimeLift.inertia_root (i : v.ideal.inertia (K ≃ₐ[ℚ] K))
    {ζ : K} (hm : 0 < m) (hz : IsPrimitiveRoot ζ m) (hg : ¬ p ∣ m) : i.val ζ = ζ := by
  have hf : IsArithFrobAt ℤ (i.val * v.frob) v.ideal := by
    intro x
    change i.val • (v.frob • x) - x ^ Nat.card (ℤ ⧸ v.ideal.under ℤ) ∈ v.ideal
    exact sub_add_sub_cancel (i.val • (v.frob • x)) (v.frob • x) _ ▸
      v.ideal.add_mem (i.property (v.frob • x)) (v.arith x)
  have h := hz.map_of_injective v.frob.symm.injective
  have he := (arithFrob_root v.over _ hf hm h hg).trans (v.frob_root hm h hg).symm
  simpa using he

theorem PrimeLift.coset_power_root (s : K ≃ₐ[ℚ] K) (i : v.ideal.inertia (K ≃ₐ[ℚ] K))
    {ζ : K} (hm : 0 < m) (hz : IsPrimitiveRoot ζ m) (hg : ¬ p ∣ m) (h : ℕ) :
    (s * (v.frob ^ h * i.val) * s⁻¹) ζ = ζ ^ (p ^ h) := by
  have hζ := hz.map_of_injective s.symm.injective
  have he (n : ℕ) : (v.frob ^ n) (s.symm ζ) = (s.symm ζ) ^ (p ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, v.frob_root hm hζ hg,
        ← pow_mul, pow_succ']
  change s ((v.frob ^ h) (i.val (s.symm ζ))) = _
  rw [v.inertia_root i hm hζ hg, he, map_pow, s.apply_symm_apply]

variable [IsCMField K]

theorem conjugation_root {ζ : K} (hm : 0 < m) (hz : IsPrimitiveRoot ζ m) :
    (conjugation K).val ζ = ζ⁻¹ := by
  let τ : K →+* ℂ := Classical.choice inferInstance
  apply τ.injective
  change τ (IsCMField.complexConj K ζ) = _
  rw [IsCMField.complexEmbedding_complexConj, map_inv₀,
    Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
      (hz.map_of_injective τ.injective).pow_eq_one hm.ne')]

/-- A collision after complex conjugation forces both divisibility by
the full label order and the exceptional residue class modulo 2^k. -/
theorem PrimeLift.long_exit {E : Type*} [Field E]
    {h Q k : ℕ} (hQ : 0 < Q) (hk : 2 ≤ k) (hg : ¬ p ∣ Q * 2 ^ k)
    {ζ : E} (hz : IsPrimitiveRoot ζ (Q * 2 ^ k))
    (τ τ' : E →+* K) (s : K ≃ₐ[ℚ] K) (i : v.ideal.inertia (K ≃ₐ[ℚ] K))
    (hlabel : τ' ζ = τ ζ)
    (he : (conjugation K).val ((s * (v.frob ^ h * i.val) * s⁻¹) (τ ζ)) = τ' ζ) :
    Q * 2 ^ k ∣ p ^ h + 1 ∧ Odd h ∧ 2 ^ k ∣ p + 1 := by
  have hm : 0 < Q * 2 ^ k := by positivity
  have ht := hz.map_of_injective τ.injective
  rw [v.coset_power_root s i hm ht hg, map_pow, conjugation_root hm ht, inv_pow,
    hlabel] at he
  have hd : Q * 2 ^ k ∣ p ^ h + 1 := by
    apply ht.dvd_of_pow_eq_one
    rw [pow_succ, inv_eq_iff_eq_inv.mp he, inv_mul_cancel₀ (ht.ne_zero hm.ne')]
  exact ⟨hd, (two_pow_dvd_pow_add_one_iff hk).mp ((dvd_mul_left _ Q).trans hd)⟩

end Colmez
