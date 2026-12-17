import ColmezArithmetic.TerminalIntegralAbove
import ColmezArithmetic.TerminalDeterminant

/-!
# The marked adelic basis in the completed weight embeddings

In the full half the diagonal is multiplication by the rational
prime on the marked row and the identity on every other row.
-/
noncomputable section
open New NumberField New.IsSplitLevel New.Space New.Exchange New.Gf Matrix Finset
open scoped Classical
namespace Colmez.Terminal
variable {E n R : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
    [Fintype R] [DecidableEq R] {N : ℕ} [Fact N.Prime]
    (ι : ℂ ≃+* PadicAlgCl N) [Λ : IsSplitLevel (weightPlaces E ι) N]
    (i : n ⊕ Unit ≃ R) (S : Finset (FinPlace E))

local notation "Pₜ" => weightPlaces E ι

theorem basis_at (w : Pₜ) :
    (basis (P := Pₜ) i S).atPlace w = reindexGL i ((diagonalPoint ι n S).atPlace w) := by
  have he : atPlaces Pₜ (basis (P := Pₜ) i S) = reindexGL i (atPlaces Pₜ (diagonalPoint ι n S)) := by
    simp [basis,diagonalPoint]
  exact Units.ext (Matrix.ext fun a b => congrArg (fun u : GL R (LocProd Pₜ) => u a b w) he)

set_option maxHeartbeats 850000 in
theorem map_basis (τ : InfinitePlace E) :
    GeneralLinearGroup.map (adeleExtension (weightEmbedding (complexToCp ι) τ))
      (basis (P := Pₜ) i S).val =
      diagGL fun r : R => if r = i (.inr ()) ∧ placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ S
        then .mk0 (N : ℂ_[N]) NeZero.out else 1 := by
  let w := placeOfEmb (weightEmbedding (complexToCp ι) τ)
  have hw : w ∈ Pₜ := mem_image.mpr ⟨τ,mem_univ _,(completed_place ι τ).symm⟩
  have h : GeneralLinearGroup.map (adeleExtension (weightEmbedding (complexToCp ι) τ))
      (basis (P := Pₜ) i S).val = reindexGL i
      (GeneralLinearGroup.map (adeleExtension (weightEmbedding (complexToCp ι) τ))
        (diagonalPoint ι n S).val) := by
    let φ : LocField w →+* ℂ_[N] :=
      (exists_placeOfEmb_extension (weightEmbedding (complexToCp ι) τ)).choose
    have hm {a : Type} [Fintype a] [DecidableEq a] (g : Gf E a) :
        GeneralLinearGroup.map (adeleExtension (weightEmbedding (complexToCp ι) τ)) g.val =
          GeneralLinearGroup.map φ (g.atPlace w) := rfl
    rw [hm,hm,basis_at ι i S ⟨w,hw⟩]
    exact Units.ext (Matrix.ext fun _ _ => rfl)
  rw [h,map_diagonal]
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  obtain ⟨a,rfl⟩ := i.surjective a
  obtain ⟨b,rfl⟩ := i.surjective b
  by_cases hab : a = b
  · subst b
    cases a <;> simp [reindexGL]
    rfl
  · simp [reindexGL,hab]

theorem map_full (τ : InfinitePlace E) :
    GeneralLinearGroup.map (adeleExtension (weightEmbedding (complexToCp ι) τ))
      (basis (P := Pₜ) i Pₜ).val =
      diagGL fun r : R => if r = i (.inr ()) then .mk0 (N : ℂ_[N]) NeZero.out else 1 := by
  have hm : placeOfEmb (weightEmbedding ι.toRingHom τ) ∈ Pₜ := mem_image_of_mem _ (mem_univ τ)
  simp only [map_basis,hm,and_true]

end Colmez.Terminal
