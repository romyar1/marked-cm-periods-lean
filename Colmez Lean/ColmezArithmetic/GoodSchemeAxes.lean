import ColmezArithmetic.GoodSchemeChart

/-!
# The marked embeddings index the primitive tangent directions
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

open Local.Good Local.Ordinary
open scoped Matrix

variable {I : Type} (e : I ≃ InfinitePlace s.L)

omit [IsGalois ℚ K] in
theorem scheme_axis_injective : Function.Injective (s.index M B ∘ e) := by
  intro i j he
  apply e.injective
  have h := congrArg (fun t => (ω.comp M.ι).comp (B.τ t)) he
  change (ω.comp M.ι).comp (B.τ (s.index M B (e i))) =
    (ω.comp M.ι).comp (B.τ (s.index M B (e j))) at h
  rw [s.index_spec,s.index_spec] at h
  have h' := congrArg (fun f : s.L →ₐ[ℚ] ℂ => InfinitePlace.mk f.toRingHom) h
  change InfinitePlace.mk (Φ (e i)) = InfinitePlace.mk (Φ (e j)) at h'
  rwa [New.mk_Φ,New.mk_Φ] at h'

variable [Fintype I]

def schemeAxes : I ≃ Fin B.n :=
  Equiv.ofBijective (s.index M B ∘ e) (by
    have hi := s.scheme_axis_injective M B e
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,?_⟩
    have hl := Fintype.card_le_of_injective _ hi
    have he := Fintype.card_congr e
    rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces] at he
    have hd := InfinitePlace.card_add_two_mul_card_eq_rank s.L
    have hs : 2 * B.n = Module.finrank ℚ s.L := B.size
    rw [Fintype.card_fin] at hl ⊢
    omega)

def primitiveVector (i : I) : B.C.lattice :=
  ⟨Pi.single (s.schemeAxes M B e i) 1,
    (B.frame.primitive _ _).mpr ⟨1,map_one _⟩⟩

omit [IsGalois ℚ K] in
theorem embedded_primitive [DecidableEq I] (i : I) :
    s.embeddedTangent M B p ι e (s.primitiveVector M B e i) = Pi.single i 1 := by
  funext j
  change (ι ((Pi.single (s.schemeAxes M B e i) 1 : Fin B.n → B.L) (s.schemeAxes M B e j)) : ℂ_[p.val]) =
    (Pi.single i 1 : I → ℂ_[p.val]) j
  by_cases h : j = i
  · subst j
    simp
  simp [h]
end Colmez.ChosenBottom.Stage
