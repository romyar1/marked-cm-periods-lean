import ColmezArithmetic.RayPrimeSeries
import New.Reduction.Zeros.HeckeThetaFold

/-!
# The Gaussian comparison for all totally real line fields

Use Poisson inversion for the ideal theta series attached to a primitive
ray character, including its full complex root factor. Oddness at each
real place specifies the parity list in the Mellin identity.
-/
noncomputable section
open SharedLean.Artin NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical
namespace Colmez.Ray
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

theorem parity_full {m : Ideal (𝓞 F)} (hm : m ≠ ⊥) (ψ : RayClassCharacter F m)
    (ho : OddSigns ψ) : New.realSignFinset hm ψ = Finset.univ := by
  unfold New.realSignFinset
  apply Finset.filter_true_of_mem
  intro v _
  generalize_proofs h
  exact ho v _ h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2

theorem gaussian : GaussianTheory F := by
  intro m hm ψ hp hn ho
  obtain ⟨⟨hε,hinv⟩,hf⟩ := New.gaussThetaFold_of_isPrimitive F hm ψ hp hn
  refine ⟨New.entireRayHeckeL F ψ,New.idealThetaSeries F
    (New.parityList F (New.realSignFinset hm ψ)) ψ,_,ideal_series hm ψ hn,hε,?_,hinv⟩
  intro z hz
  have h := (New.HasThetaFold.hasMellin_idealThetaSeries
    (New.parityList_ne_nil F _) hf).1 z hz
  rw [New.heckeGamma_parityList_eq_kappa F _ hz, parity_full F hm ψ ho] at h
  rw [parity_full F hm ψ ho]
  exact h

end Colmez.Ray
