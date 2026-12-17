import ColmezArithmetic.GoodCoordinateLattice
import ColmezArithmetic.GoodTangentReduction
import ColmezArithmetic.GoodSpanningChart
import ColmezArithmetic.GoodJacobianComparison

/-!
# A coordinate lattice equality supplies the smooth tangent base change
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField IsLocalRing Module
open scoped Matrix Classical
attribute [local instance] periodPrime
attribute [local instance] Ideal.Quotient.field

variable {L U I T : Type} [Field L] [NumberField L] [Fintype U] [Fintype I] [Fintype T]
    (p : Nat.Primes) (φ : L →+* PadicAlgCl p.val)

set_option maxHeartbeats 500000 in
theorem jacobianComparison_of_lattice (M : Submodule (𝓞 L) (U → L)) (hM : M.FG)
    {J : Matrix T I ℂ_[p.val]} {x : M → I → ℂ_[p.val]}
    (hd : Fintype.card U ≤ Fintype.card T) (ha : ∀ m n, x (m+n) = x m + x n)
    (hs : ∀ (b : 𝓞 L) m, x (b • m) = (integralAt p φ b).val • x m)
    (h : CoordinateLattice (fun m => J *ᵥ x m)) :
    JacobianComparison M (placeOfEmb φ).asIdeal (residueEmbedding p φ _ rfl) J x := by
  let P := (placeOfEmb φ).asIdeal
  let := (residueEmbedding p φ (placeOfEmb φ) rfl).toAlgebra
  let N : Submodule (𝓞 L) M := P • ⊤
  have : Module.Finite (𝓞 L) M := Module.Finite.iff_fg.mpr hM
  have : Module.Finite (𝓞 L ⧸ P) (M ⧸ N) :=
    Module.Finite.of_restrictScalars_finite (𝓞 L) (𝓞 L ⧸ P) _
  obtain ⟨u,hu,hspan⟩ := h.reduction
  obtain ⟨g,hg⟩ := tangent_reduction p φ (J := J) ha hs hu
  have he : Submodule.span (ResidueField (valRingCp p.val)) (Set.range g) = ⊤ := by
    apply eq_top_iff.mpr
    rw [← hspan]
    refine Submodule.span_mono ?_
    rintro _ ⟨m,rfl⟩
    exact ⟨_,hg m⟩
  exact ⟨g,baseChange_of_span g he ((lattice_fibre_le M hM P).trans hd),
    fun m => ⟨u m,hu m,(hg m).symm⟩⟩

end Colmez.Local.Good
