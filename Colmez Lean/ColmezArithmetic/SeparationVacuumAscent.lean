import ColmezArithmetic.SeparationVacuumProduct

/-!
# Transport at every rank from the primitive rank-one section

The exponent in an exterior product of sections is the cardinality
of the index set. Under a permutation of infinite places, restriction
of a multi-index to one column commutes with that permutation.
-/

noncomputable section
open New New.Space New.stdLattice NumberField Matrix Finset MvPowerSeries
open scoped Classical Matrix
namespace Colmez.Vacuum

variable {I I' n : Type} [Fintype I] [Fintype I'] [Fintype n]

omit [Fintype I] in
private theorem coeff_permute (e : I ≃ I') (F : MvPowerSeries (I' × n) ℂ)
    (a : I × n →₀ ℕ) :
    coeff a (rename (Prod.map e.symm id) F) =
      coeff (Finsupp.equivMapDomain (e.prodCongr (Equiv.refl n)) a) F := by
  let b := e.prodCongr (Equiv.refl n)
  have he : Finsupp.embDomain b.symm.toEmbedding (Finsupp.equivMapDomain b a) = a := by
    ext p
    obtain ⟨q, rfl⟩ := b.symm.surjective p
    exact (Finsupp.embDomain_apply_self b.symm.toEmbedding _ q).trans
      (Finsupp.equivMapDomain_apply b a q)
  have h := coeff_embDomain_rename b.symm.toEmbedding F (Finsupp.equivMapDomain b a)
  rw [he] at h
  exact h

omit [Fintype n] in
private theorem slice_permute (e : I ≃ I') (a : I × n →₀ ℕ) (i : n) :
    slice (Finsupp.equivMapDomain (e.prodCongr (Equiv.refl n)) a) i =
      Finsupp.equivMapDomain (e.prodCongr (Equiv.refl Unit)) (slice a i) := by
  ext p
  rw [slice_apply, Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply, slice_apply]
  rfl

variable {E E' : Type} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E'] [DecidableEq n] {ε : n → ℤˣ}
    (V : Space E n ε) [V.IsStd] (V' : Space E' n ε) [V'.IsStd]
    {σ : ℂ →+* ℂ} {β : 𝔸f E →+ 𝔸f E'} {e : InfinitePlace E ≃ InfinitePlace E'}
    {s : InfinitePlace E → ℂ} {t : InfinitePlace E' → ℂ}

def primitive (E : Type) [Field E] [CMType E] [WeilData E] (c : ℂ) (z : 𝔸f E) :=
  (stdSpace E Unit).ϱ (finVec fun _ : Unit => z) (c • (stdSpace E Unit).vacElem)

private theorem normalized_prod (s : InfinitePlace E → ℂ) (c : ℂ)
    (x : n → 𝔸f E) (a : InfinitePlace E × n →₀ ℕ) :
    coeff a (V.jetSeriesPi s (V.ϱ (finVec x) (c ^ Fintype.card n • V.vacElem))) =
      ∏ i : n, coeff (slice a i) ((stdSpace E Unit).jetSeriesPi s (primitive E c (x i))) := by
  simp only [primitive, map_smul, coeff_prod V, smul_eq_mul,
    prod_mul_distrib, prod_const, card_univ]

theorem product_jets {c₀ c : ℂ}
    (h : ∀ z : 𝔸f E, IsJetConjugateToPi σ e s t (primitive E c₀ z) (primitive E' c (β z)))
    (x : n → 𝔸f E) :
    IsJetConjugateToPi σ e s t (V.ϱ (finVec x) (c₀ ^ Fintype.card n • V.vacElem))
      (V'.ϱ (finVec (β ∘ x)) (c ^ Fintype.card n • V'.vacElem)) := by
  refine MvPowerSeries.ext fun a => ?_
  rw [coeff_map, coeff_permute, normalized_prod, normalized_prod, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [slice_permute, ← coeff_permute, ← coeff_map]
  exact congrArg (coeff (slice a i)) (h (x i))

end Colmez.Vacuum
