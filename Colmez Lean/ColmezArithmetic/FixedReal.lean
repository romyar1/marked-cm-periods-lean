import ColmezArithmetic.FixedDisc

/-!
# The actual real embeddings underlying the bottom blocks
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

open IsCMField

local notation "R" => maximalRealSubfield a.F

/-- The bottom real subfield inside the stage. -/
def realInclusion : R →ₐ[ℚ] s.L :=
  (algebraMap a.F s.L).toRatAlgHom.comp (algebraMap R a.F).toRatAlgHom

/-- Lift the real place of each bottom block through the chosen
marked splitting field. -/
def realLabel (i : InfinitePlace a.F) : R →ₐ[ℚ] M.M :=
  (embedding_lift (ω.comp M.ι) (M.ρ.comp s.realInclusion)
    ((equivInfinitePlace a.F i).embedding.toRatAlgHom)).choose

omit [IsGalois ℚ K] in
theorem realLabel_spec (i : InfinitePlace a.F) :
    (ω.comp M.ι).comp (s.realLabel M i) =
      (equivInfinitePlace a.F i).embedding.toRatAlgHom :=
  (embedding_lift (ω.comp M.ι) (M.ρ.comp s.realInclusion)
    ((equivInfinitePlace a.F i).embedding.toRatAlgHom)).choose_spec

def realEmbedding (i : InfinitePlace a.F) : R →ₐ[ℚ] ℂ_[p.val] :=
  (UniformSpace.Completion.coeRingHom.comp
    ((s.restricted M B p ι).comp (s.realLabel M i).toRingHom)).toRatAlgHom

omit [IsGalois ℚ K] in
theorem realEmbedding_injective : Function.Injective (s.realEmbedding M B p ι) := by
  intro i j he
  have hl : s.realLabel M i = s.realLabel M j := by
    ext z
    exact (s.restricted M B p ι).injective
      ((UniformSpace.Completion.coe_injective _ ) (AlgHom.congr_fun he z))
  have h := (s.realLabel_spec M i).symm.trans
    ((congrArg (ω.comp M.ι).comp hl).trans (s.realLabel_spec M j))
  apply (equivInfinitePlace a.F).injective
  have h' : (equivInfinitePlace a.F i).embedding = (equivInfinitePlace a.F j).embedding :=
    congrArg AlgHom.toRingHom h
  simpa only [InfinitePlace.mk_embedding] using congrArg InfinitePlace.mk h'

omit [IsGalois ℚ K] in
theorem realLabel_restrict (v : InfinitePlace s.L) :
    s.realLabel M (s.bottomBlock v) = (s.label M v).comp s.realInclusion := by
  have he : (equivInfinitePlace a.F (s.bottomBlock v)).embedding =
      (Φ v).comp s.realInclusion.toRingHom := by
    rw [equivInfinitePlace_apply, bottomBlock, InfinitePlace.comap_mk,
      InfinitePlace.embedding_mk_eq_of_isReal
        (InfinitePlace.isReal_mk_iff.mp (IsTotallyReal.isReal _))]
    rfl
  ext z
  apply (ω.comp M.ι).injective
  have hh := AlgHom.congr_fun (s.realLabel_spec M (s.bottomBlock v)) z
  rw [he] at hh
  refine hh.trans ?_
  exact (AlgHom.congr_fun (s.label_spec M v) (s.realInclusion z)).symm

end Colmez.ChosenBottom.Stage
