import ColmezArithmetic.GoodWildChart

/-!
# The actual Frobenius rows of the marked Lie axes
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

attribute [local instance] rayPrime
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)
variable {I : Type} [Fintype I] (e : I ≃ InfinitePlace s.L)

omit [IsGalois ℚ K] in
theorem label_injective : Function.Injective (s.label M) := by
  intro v w he
  have h := congrArg (fun f => (ω.comp M.ι).comp f) he
  rw [s.label_spec,s.label_spec] at h
  have h' := congrArg (fun f : s.L →ₐ[ℚ] ℂ => InfinitePlace.mk f.toRingHom) h
  change InfinitePlace.mk (Φ v) = InfinitePlace.mk (Φ w) at h'
  rwa [New.mk_Φ,New.mk_Φ] at h'

omit [IsGalois ℚ K] in
theorem label_surjective {ρ : s.L →ₐ[ℚ] M.M} (hρ : ρ ∈ s.localType M) :
    ∃ v, s.label M v = ρ := by
  let f := (ω.comp M.ι).comp ρ
  let v := InfinitePlace.mk f.toRingHom
  have he : Φ v = f.toRingHom := s.represents.place (η := f) hρ
  refine ⟨v,?_⟩
  apply AlgHom.ext
  intro z
  apply (ω.comp M.ι).injective
  have h := AlgHom.congr_fun (s.label_spec M v) z
  change (ω.comp M.ι) (s.label M v z) = Φ v z at h
  rw [he] at h
  exact h

/-- The finite set of Lie axes over the nth residue embedding,
as measured from the specified axis. -/
def frobeniusRow (i : I) (n : ℕ) : Finset I :=
  univ.filter (fun q => s.label M (e q) ∈
    residueFiber (s.label M (e i)) p (s.restricted M B p ι) n)

omit [IsGalois ℚ K] in
theorem frobeniusRow_card (i : I) (n : ℕ) :
    (s.frobeniusRow M B p ι e i n).card =
      residueMarked (s.localType M) (s.label M (e i)) p (s.restricted M B p ι) n := by
  classical
  let : DecidablePred (fun ρ : s.L →ₐ[ℚ] M.M => ρ ∈ s.localType M) := Classical.decPred _
  unfold frobeniusRow residueMarked
  apply card_bij (fun q _ => s.label M (e q))
  · intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).2,s.label_mem M _⟩
  · intro q _ r _ h
    exact e.injective (s.label_injective M h)
  intro ρ hρ
  obtain ⟨v,hv⟩ := s.label_surjective M (mem_filter.mp hρ).2
  obtain ⟨q,rfl⟩ := e.surjective v
  exact ⟨q,mem_filter.mpr ⟨mem_univ _,hv.symm ▸ (mem_filter.mp hρ).1⟩,hv⟩
end Colmez.ChosenBottom.Stage
