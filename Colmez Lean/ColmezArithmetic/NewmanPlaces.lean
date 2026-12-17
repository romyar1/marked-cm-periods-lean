import ColmezArithmetic.NewmanFrobenius

/-!
# Conjugacy and support of local conductor terms

Transporting the prime conjugates every higher ramification group.
The two cutoffs used to define the sums can first be extended to a
common bound, without assuming that they are equal.
-/

noncomputable section
open Finset NumberField SharedLean.CM
open scoped Classical Pointwise
namespace Colmez
section
variable {G R : Type*} [Group G] [Fintype G] [CommRing R] [MulSemiringAction G R]
  {P : Ideal R} {u : G → ℂ}

theorem localArtin_of_trivial_inertia (h : P.inertia G = ⊥) (u : G → ℂ) :
    localArtin G P u = 0 := by
  change _ * (∑ j ∈ range _, ∑ g : lowerGroup G P j, (u 1 - u g.val)) = 0
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun j _ => sum_eq_zero fun g _ => sub_eq_zero.mpr ?_
  have hg : g.val ∈ P.inertia G := fun x =>
    Ideal.pow_le_self (Nat.succ_ne_zero j) (g.property x)
  rw [h, Subgroup.mem_bot] at hg
  rw [hg]

theorem inertia_card_smul (g : G) (P : Ideal R) :
    Fintype.card ((g • P).inertia G) = Fintype.card (P.inertia G) := by
  rw [Ideal.inertia_smul]
  exact (Fintype.card_congr ((MulAut.conj g).subgroupMap (P.inertia G)).toEquiv).symm

private theorem lower_sum_smul (s : G) (P : Ideal R) (j : ℕ) (hu : IsClass u) :
    (∑ g : lowerGroup G (s • P) j, (u 1 - u g.val)) =
      ∑ g : lowerGroup G P j, (u 1 - u g.val) := by
  rw [lowerGroup, ← smul_pow', Ideal.inertia_smul, lowerGroup]
  symm
  exact Fintype.sum_equiv ((MulAut.conj s).subgroupMap _).toEquiv _ _
    (fun g => congrArg (u 1 - ·) (hu s g.val).symm)

variable [FaithfulSMul G R] [IsDedekindDomain R]

theorem localArtin_extend (hp : Prime P) {N : ℕ} (hn : ramificationCutoff G P ≤ N)
    (u : G → ℂ) :
    localArtin G P u = (Fintype.card (P.inertia G) : ℂ)⁻¹ *
      ∑ j ∈ range N, ∑ g : lowerGroup G P j, (u 1 - u g.val) := by
  change (Fintype.card (P.inertia G) : ℂ)⁻¹ *
    (∑ j ∈ range (ramificationCutoff G P), ∑ g : lowerGroup G P j, (u 1 - u g.val)) = _
  congr 1
  refine sum_subset (range_mono hn) fun j _ hj => ?_
  have h : ramificationCutoff G P ≤ j := le_of_not_gt (mt mem_range.mpr hj)
  refine sum_eq_zero fun g _ => sub_eq_zero.mpr ?_
  have hg : g.val ∈ (⊥ : Subgroup G) := (lowerGroup_trivial hp h).le g.property
  rw [Subgroup.mem_bot.mp hg]

theorem localArtin_smul (s : G) (hp : Prime P) (hs : Prime (s • P)) (hu : IsClass u) :
    localArtin G (s • P) u = localArtin G P u := by
  let N := max (ramificationCutoff G (s • P)) (ramificationCutoff G P)
  rw [localArtin_extend hs (show ramificationCutoff G (s • P) ≤ N from le_max_left _ _) u,
    localArtin_extend hp (show ramificationCutoff G P ≤ N from le_max_right _ _) u,
    inertia_card_smul]
  simp_rw [lower_sum_smul _ _ _ hu]

end

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {p : ℕ}
    {P : Ideal (𝓞 K)}

theorem localArtin_outside_different (hp : p.Prime) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (h : P ∉ differentSupport K)
    (u : (K ≃ₐ[ℚ] K) → ℂ) : localArtin (K ≃ₐ[ℚ] K) P u = 0 := by
  apply localArtin_of_trivial_inertia
  have hi := Nat.prime_iff_prime_int.mp hp
  have hn : Ideal.span {(p : ℤ)} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hi.ne_zero
  have := (Ideal.isPrime_span_singleton_of_prime hi).isMaximal hn
  have := Ring.HasFiniteQuotients.finiteQuotient hn
  have hd : ¬ P ∣ differentIdeal ℤ (𝓞 K) := by
    intro hd
    apply h
    exact Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff differentIdeal_ne_bot).mpr
      ⟨inferInstance, Ideal.dvd_iff_le.mp hd⟩)
  have := not_dvd_differentIdeal_iff.mp hd
  rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn (Ideal.span {(p : ℤ)}),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ P (K ≃ₐ[ℚ] K),
    Ideal.ramificationIdx_eq_one_of_isUnramifiedAt]

/-- Transport of the local conductor over one rational prime. -/
theorem PrimeLift.local_eq (v : PrimeLift K p) (hp : p.Prime) [P.IsPrime]
    [P.LiesOver (Ideal.span {(p : ℤ)})] {u : (K ≃ₐ[ℚ] K) → ℂ} (hu : IsClass u) :
    localArtin (K ≃ₐ[ℚ] K) P u = localArtin (K ≃ₐ[ℚ] K) v.ideal u := by
  have := v.over
  have := v.prime
  have := integer_aut_faithful K
  have hn : Ideal.span {(p : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.prime_iff_prime_int.mp hp).ne_zero
  have hv := (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hn v.ideal)).mpr v.prime
  have hP := (Ideal.prime_iff_isPrime (Ideal.ne_bot_of_liesOver_of_ne_bot hn P)).mpr inferInstance
  have he : P ∈ MulAction.orbit (K ≃ₐ[ℚ] K) v.ideal := by
    rw [Algebra.IsInvariant.orbit_eq_primesOver ℤ _ _ (Ideal.span {(p : ℤ)})]
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨g, rfl⟩ := he
  exact localArtin_smul g hv hP hu

end Colmez
