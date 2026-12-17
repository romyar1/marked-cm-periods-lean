import ColmezArithmetic.FixedMultiplier

/-!
# Bottom block actions in the marked splitting field
-/

noncomputable section
open New NumberField SharedLean.CM Finset
open scoped Classical Pointwise
namespace Colmez.ChosenBottom.Stage
open Scales

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [IsGalois ℚ K]
    {ω : Qbar →ₐ[ℚ] ℂ} {j : K →ₐ[ℚ] Qbar} {S : EmbeddingType E} {τ : E →ₐ[ℚ] K}
    {a : ChosenBottom S ((ω.comp j).comp τ)} {x : ℕ}
    (s : a.Stage x) (M : MarkedSplitting ω j τ s.field)
    (B : CMModel (ω.comp M.ι) (s.field.induce S))
    (p : Nat.Primes) (ι : B.L →+* PadicAlgCl p.val)

/-- The p-adic realization of the chosen bottom embedding. -/
def bottomLabel (i : InfinitePlace a.F) : a.F →ₐ[ℚ] M.M :=
  (embedding_lift (ω.comp M.ι) (M.ρ.comp (algebraMap a.F s.L).toRatAlgHom)
    (Φ i).toRatAlgHom).choose

omit [IsGalois ℚ K] in
theorem bottomLabel_spec (i : InfinitePlace a.F) :
    (ω.comp M.ι).comp (s.bottomLabel M i) = (Φ i).toRatAlgHom :=
  (embedding_lift (ω.comp M.ι) (M.ρ.comp (algebraMap a.F s.L).toRatAlgHom)
    (Φ i).toRatAlgHom).choose_spec

def bottomEmbedding (i : InfinitePlace a.F) : a.F →+* PadicAlgCl p.val :=
  (s.restricted M B p ι).comp (s.bottomLabel M i).toRingHom

omit [IsGalois ℚ K] in
theorem bottomLabel_restrict (v : InfinitePlace s.L) :
    s.bottomLabel M (s.bottomBlock v) = (s.label M v).comp (algebraMap a.F s.L).toRatAlgHom := by
  obtain ⟨w,hw⟩ := s.induced v
  have he : Φ (s.bottomBlock v) = (Φ v).comp (algebraMap a.F s.L) := by
    rw [bottomBlock, hw, New.mk_Φ]
  ext z
  apply (ω.comp M.ι).injective
  have hh := AlgHom.congr_fun (s.bottomLabel_spec M (s.bottomBlock v)) z
  rw [he] at hh
  refine hh.trans ?_
  exact (AlgHom.congr_fun (s.label_spec M v) (algebraMap a.F s.L z)).symm

omit [IsGalois ℚ K] in
theorem bottom_multiplier (hp : p.val ∣ a.Q) (i : InfinitePlace a.F) :
    ∃ (v : 𝓞 a.F) (n : ℕ), v * star v = (n : 𝓞 a.F) ∧
      ‖(s.bottomEmbedding M B p ι i v : ℂ_[p.val])‖ = 1 ∧ ‖(n : ℂ_[p.val])‖ < 1 := by
  let := a.t
  obtain ⟨v,n,hv,hu,hn⟩ := Local.Fixed.unit_multiplier p (s.bottomEmbedding M B p ι i)
    (a.refined.separated p.property hp)
  exact ⟨v,n,hv,by rw [PadicComplex.norm_extends]; exact hu,hn⟩

end Colmez.ChosenBottom.Stage
