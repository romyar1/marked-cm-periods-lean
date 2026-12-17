import ColmezArithmetic.SeparationTower
import Lib.ClassField.Global.Chebotarev

/-!
# A fixed auxiliary prime by qualitative Chebotarev

In the normal closure we ask for a prime of prime norm in the kernel
of the cyclotomic character. Excluding a finite set by norm ensures
both freshness and absence of ramification.
-/

noncomputable section
open New NumberField IsDedekindDomain
open scoped Classical
namespace Colmez

private theorem split_of_prime_norm {H : Type} [Field H] [NumberField H] [IsGalois ℚ H]
    {p : ℕ} (hp : p.Prime) (hd : (discr H).natAbs < p) (v : FinPlace H) (hv : v.q = p) :
    SplitsCompletely H p := by
  have : Fact p.Prime := ⟨hp⟩
  have hnd : ¬ (p : ℤ) ∣ discr H := by
    intro h
    have h' := Int.natAbs_dvd_natAbs.mpr h
    exact hd.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero H)) h')
  have hlie (w : FinPlace H) (hw : (p : 𝓞 H) ∈ w.asIdeal) :
      w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
    have hm : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    refine ⟨hm.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ w.asIdeal))
      ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
    simpa [Ideal.mem_under] using hw
  have hvm : (p : 𝓞 H) ∈ v.asIdeal := hv ▸ v.asIdeal.absNorm_mem
  have := hlie v hvm
  intro w hw
  have := hlie w hw
  refine ⟨?_, natCast_notMem_sq_of_not_dvd_discr hnd w⟩
  rw [w.q_eq_pow_inertiaDeg hw,
    Ideal.inertiaDeg_eq_of_isGaloisGroup (Ideal.span {(p : ℤ)}) w.asIdeal v.asIdeal (H ≃ₐ[ℚ] H),
    ← v.q_eq_pow_inertiaDeg hvm, hv]

/-- Arbitrarily large completely split primes congruent to 1 modulo m. -/
theorem exists_split_modEq_gt (H : Type) [Field H] [NumberField H] [IsGalois ℚ H]
    (m B : ℕ) [NeZero m] :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ p ≡ 1 [MOD m] ∧ SplitsCompletely H p := by
  let : Algebra H Ω := (Ω.fieldEmb H).toAlgebra
  let W : Set Gal(Ω/H) := (cyclotomicCharMod (Γ := Gal(Ω/H)) Ω m).ker
  have ho : IsOpen W := (Fact.out : (cyclotomicCharMod (Γ := Gal(Ω/H)) Ω m).ker.IsOpen)
  let R := max B (max m (discr H).natAbs)
  have hfin : {v : FinPlace H | v.q ≤ R}.Finite :=
    (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 H) R).preimage
      HeightOneSpectrum.asIdeal_injective.injOn
  obtain ⟨v, hv, hp, A, ha, σ, hσ, hf, -⟩ :=
    chebotarev ho ⟨1, Subgroup.one_mem _⟩ hfin
  obtain ⟨hb, hm, hd⟩ := show B < v.q ∧ m < v.q ∧ (discr H).natAbs < v.q by
    simpa [R, max_lt_iff] using (show R < v.q from lt_of_not_ge hv)
  have hu : A.valuation (m : Ω) = 1 := by
    apply ha.valuation_natCast_eq_one_iff.mpr
    intro hmem
    have hdvd : v.q ∣ Ideal.absNorm (Ideal.span {(m : 𝓞 H)}) :=
      map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hmem)
    rw [Ideal.absNorm_span_natCast] at hdvd
    exact hm.not_ge (Nat.le_of_dvd (NeZero.pos m) (hp.dvd_of_dvd_pow hdvd))
  exact ⟨v.q, hp, hb, (hf.mem_ker_cyclotomicCharMod_iff hu).mp hσ, split_of_prime_norm hp hd v rfl⟩

variable {K F : Type} [Field K] [CMType K] [Field F] [CMType F]

theorem BottomData.refine (d : BottomData K F) : Nonempty (RefinedBottom d) := by
  have : NeZero d.Q₀ := ⟨d.modulus_pos.ne'⟩
  obtain ⟨p, hp, hgt, he, hs⟩ := exists_split_modEq_gt (galoisClosureC F) d.Q₀ d.Q₀
  exact ⟨⟨p, hp, hgt, he, hs⟩⟩

/-- The auxiliary fields, fixed split prime and extension of the original
mark need no quantitative prime estimate. -/
theorem exists_refined_bottom (w : InfinitePlace K) :
    ∃ (F : Type) (_ : Field F) (_ : CMType F) (d : BottomData K F),
      Nonempty (RefinedBottom d) ∧ ∃ v : InfinitePlace F, (Φ v).comp d.embedding = Φ w := by
  obtain ⟨F, hF, t, ⟨d⟩⟩ := exists_bottom_data K
  exact ⟨F, hF, t, d, d.refine, d.induced.lift_mark w⟩

end Colmez
