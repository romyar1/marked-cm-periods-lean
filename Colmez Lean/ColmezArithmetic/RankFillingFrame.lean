import ColmezArithmetic.RankFillingResidue

/-!
# Assembly of rational, archimedean and finite coordinates

A finite change of basis that carries integral elements to integral
elements and agrees on the individual residue fields gives the
reduction compatibility for the single principal modulus.
-/

noncomputable section
open New New.Space New.Filling NumberField MeasureTheory Measure
open scoped Classical

namespace Colmez.RankFilling
variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {𝔰 : Shape} {S : Filling E 𝔰} {𝔪 : Modulus E} {ε : ι → ℤˣ}
    {V : Space E ι ε} {e : 𝔰.BesselIndex ≃ ι}

structure Frame (S : Filling E 𝔰) (V : Space E ι ε) (e : 𝔰.BesselIndex ≃ ι) where
  real : GInf E ε ≃ᵐ (InfinitePlace E → 𝔰.G₁)
  measure : MeasurePreserving real
  rat : S.G E ≃* V.Γ
  finite : Gf E ι ≃* S.GFin
  shift : S.GFin
  real_mul : ∀ (γ : S.G E) (x : GInf E ε),
    real ((rat γ).val.1 * x) = S.ratToInf γ * real x
  finite_rat : ∀ γ : S.G E,
    shift * finite (rat γ).val.2 * shift⁻¹ = S.ratToFin γ
  integral : ∀ v, finite v ∈ S.latticeStabilizer ↔ v ∈ stdLevel E ι
  reduces : ∀ k : stdLevel E ι,
    relabel S e (S.reduction ⟨finite k.val, (integral k.val).mpr k.prop⟩) =
      stdLevel.reduceFamily (place S) k

variable (B : Frame S V e) (h : IdealMatch S 𝔪)

set_option maxHeartbeats 400000 in
def Frame.chart (B : Frame S V e) (h : IdealMatch S 𝔪) :
    Chart S V 𝔪 (residueEquiv h e).toMonoidHom where
  real := B.real
  measure := B.measure
  rat := B.rat
  finite := B.finite
  shift := B.shift
  real_mul := B.real_mul
  finite_rat := B.finite_rat
  reduction v t := by
    constructor
    · rintro ⟨u,hu,he⟩
      have hv := (B.integral v).mp (he ▸ u.prop)
      refine ⟨⟨v,hv⟩, (residueEquiv_iff h e _ t).mpr ?_,rfl⟩
      rw [← B.reduces, ← hu]
      exact congrArg (fun r ↦ relabel S e (S.reduction r)) (Subtype.ext he.symm)
    · rintro ⟨k,hk,rfl⟩
      refine ⟨⟨B.finite k.val,(B.integral k.val).mpr k.prop⟩,?_,rfl⟩
      apply (relabel S e).injective
      exact (B.reduces k).trans ((residueEquiv_iff h e k t).mp hk)

end Colmez.RankFilling
