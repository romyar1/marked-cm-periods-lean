import ColmezArithmetic.SeparationSizeEdges

/-!
# Heights per dimension for an induced type

Inflation identifies the period and conductor at each lift of one
mark. All restriction fibres are equinumerous by Galois transitivity.
Consequently the heights per dimension agree, in either metric, once
comparison symbols for the two models are supplied. This argument
does not invoke the final period formula or a product decomposition of
the underlying CM abelian scheme.
-/

noncomputable section
open NumberField SharedLean.CM Finset
open scoped Classical Real
namespace Colmez.MarkedSplitting

theorem sum_fibres {m n : ℕ} (pr : Fin m → Fin n) (d : ℕ)
    (hd : ∀ k, (univ.filter fun i => pr i = k).card = d) (u : Fin n → ℂ) :
    (∑ i, u (pr i)) = d * ∑ k, u k := by
  have hm (i : Fin m) (_ : i ∈ univ) : pr i ∈ univ := mem_univ _
  rw [← sum_fiberwise_of_maps_to hm, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← hd k, ← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun i hi => congrArg u (mem_filter.mp hi).2

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {F : Overfield ((ω.comp j).comp τ)} (M : MarkedSplitting ω j τ F)
    (B : CMModel (ω.comp M.ι) (F.induce S)) (A : CMModel (ω.comp j) S)

private theorem lift_count (pr : Fin B.n → Fin A.n)
    (hpr : ∀ i, (B.τ i).comp F.incl = M.incl.comp (A.τ (pr i))) (k : Fin A.n) :
    (univ.filter fun i => pr i = k).card =
      (univ.filter fun ρ : F.L →ₐ[ℚ] M.M => ρ.comp F.incl = M.incl.comp (A.τ k)).card := by
  refine card_bij (fun i _ => B.τ i) ?_ (fun _ _ _ _ e => B.distinct e) ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by rw [hpr, (mem_filter.mp hi).2]⟩
  · intro ρ hρ
    have he := (mem_filter.mp hρ).2
    have hm : ρ ∈ Set.range B.τ := by
      rw [B.covers]
      change (ω.comp M.ι).comp (ρ.comp F.incl) ∈ S.val
      rw [he]
      change (ω.comp (M.ι.comp M.incl)).comp (A.τ k) ∈ S.val
      rw [M.compatible]
      exact A.mark k
    obtain ⟨i, rfl⟩ := hm
    have hi : pr i = k := A.distinct (AlgHom.ext fun x => M.incl.injective
      (AlgHom.congr_fun ((hpr i).symm.trans he) x))
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

theorem uniform_count (pr : Fin B.n → Fin A.n)
    (hpr : ∀ i, (B.τ i).comp F.incl = M.incl.comp (A.τ (pr i))) (k t : Fin A.n) :
    (univ.filter fun i => pr i = k).card = (univ.filter fun i => pr i = t).card := by
  rw [M.lift_count B A pr hpr k, M.lift_count B A pr hpr t]
  obtain ⟨g, hg⟩ := exists_transport (M.incl.comp (A.τ k)) (M.incl.comp (A.τ t))
  refine card_bij (fun ρ _ => g • ρ) ?_ (fun _ _ _ _ he => MulAction.injective g he) ?_
  · intro ρ hρ
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change g • (ρ.comp F.incl) = _
    rw [(mem_filter.mp hρ).2, hg]
  · intro ρ hρ
    refine ⟨g⁻¹ • ρ, mem_filter.mpr ⟨mem_univ _, ?_⟩, smul_inv_smul _ _⟩
    change g⁻¹ • (ρ.comp F.incl) = _
    rw [(mem_filter.mp hρ).2, ← hg, inv_smul_smul]

variable [IsGalois ℚ K] {P : AbsolutePeriod}

private theorem mark_values (P : AbsolutePeriod) {i : Fin B.n} {k : Fin A.n}
    (hi : (B.τ i).comp F.incl = M.incl.comp (A.τ k)) :
    -periodOn P M.ι (marked (splitType (ω.comp M.ι) (F.induce S)) (B.τ i)) -
      conductor M.M (marked (splitType (ω.comp M.ι) (F.induce S)) (B.τ i)) / 2 =
    -periodOn P j (marked (splitType (ω.comp j) S) (A.τ k)) -
      conductor K (marked (splitType (ω.comp j) S) (A.τ k)) / 2 := by
  have he : (marked (splitType (ω.comp M.ι) (F.induce S)) (B.τ i) :
      (M.M ≃ₐ[ℚ] M.M) → ℂ) = marked (splitType (ω.comp M.ι) S) (M.incl.comp (A.τ k)) := by
    rw [← hi]
    exact marked_preimage (fun ρ : F.L →ₐ[ℚ] M.M => ρ.comp F.incl)
      (fun _ _ => rfl) (splitType (ω.comp M.ι) S) (B.τ i)
  have hι : (ω.comp M.ι).comp M.incl = ω.comp j := congrArg ω.comp M.compatible
  have ht : ((ω.comp M.ι).comp M.incl).comp (A.τ k) ∈ S.val := by rw [hι]; exact A.mark k
  rw [he, period_inflation, conductor_inflation _ _ _ _ ht, hι, M.compatible]

variable [IsCMField E]

theorem height_multiple (ha : A.Symbols (periodOn P j)) (hb : B.Symbols (periodOn P M.ι)) :
    ∃ d : ℕ, B.n = d * A.n ∧ B.height = d * A.height := by
  have hn : 0 < A.n := by
    have h := Module.finrank_pos (R := ℚ) (M := E)
    rw [← A.size] at h
    omega
  choose pr hpr using M.above B A
  let t : Fin A.n := ⟨0, hn⟩
  let d := (univ.filter fun i => pr i = t).card
  have hd (k : Fin A.n) : (univ.filter fun i => pr i = k).card = d := M.uniform_count B A pr hpr k t
  refine ⟨d, ?_, ?_⟩
  · have hm (i : Fin B.n) (_ : i ∈ univ) : pr i ∈ univ := mem_univ _
    have h := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one, hd, card_univ, Fintype.card_fin] at h
    exact h.symm.trans (Nat.mul_comm _ _)
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_natCast,
      B.period_height (B.periods _ hb), A.period_height (A.periods _ ha),
      total_enum B.distinct B.covers, total_enum A.distinct A.covers, map_sum, map_sum, map_sum,
      map_sum, ← sum_neg_distrib, ← sum_neg_distrib, sum_div, sum_div,
      ← sum_sub_distrib, ← sum_sub_distrib, ← sum_fibres pr d hd]
    exact sum_congr rfl fun i _ => M.mark_values B A P (hpr i)

theorem height_per_dimension (ha : A.Symbols (periodOn P j))
    (hb : B.Symbols (periodOn P M.ι)) :
    B.C.height = B.n * (A.C.height / A.n) := by
  obtain ⟨d, hn, hh⟩ := M.height_multiple B A ha hb
  have hpos : (A.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun he =>
    (Module.finrank_pos (R := ℚ) (M := E)).ne' (A.size.symm.trans (by simp [he])))
  unfold CMModel.height at hh
  have hnr : (B.n : ℝ) = d * (A.n : ℝ) := by exact_mod_cast hn
  rw [hnr] at hh ⊢
  rw [mul_assoc, mul_div_cancel₀ _ hpos]
  linarith

end Colmez.MarkedSplitting
