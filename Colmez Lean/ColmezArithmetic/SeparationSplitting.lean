import ColmezArithmetic.SeparationMarks
import ColmezArithmetic.SeparationNorm
import Lib.ClassField.Global.CMSplittingCharacters

/-!
# The splitting character for the marked tower

The norm identity makes 1 + ζ an integral unit with type product one.
Its powers give all roots of unity as δ / δ̄. The splitting-character
extension theorem then applies to this particular induced CM type.
-/

noncomputable section
open New NumberField IsCyclotomicExtension InfinitePlace
open scoped Classical
namespace Colmez
variable {K F E : Type} [Field K] [CMType K] [Field F] [CMType F] [Field E] [CMType E]
  [Algebra F E]

/-- On an induced type, the product above one infinite place is the
corresponding embedding of the relative norm. -/
theorem TypeExtends.product_over_place (h : TypeExtends (algebraMap F E))
    (w : InfinitePlace F) (x : E) :
    ∏ u : InfinitePlace E with u.comap (algebraMap F E) = w, Φ u x =
      Φ w (Algebra.norm F x) := by
  let : Algebra F ℂ := (Φ w).toAlgebra
  have hn : Φ w (Algebra.norm F x) = ∏ σ : E →ₐ[F] ℂ, σ x := Algebra.norm_eq_prod_embeddings F ℂ x
  rw [hn]
  obtain ⟨v, hv⟩ := h.lift_mark w
  have hc (σ : E →ₐ[F] ℂ) : Φ (InfinitePlace.mk σ) = σ.toRingHom := by
    let ρ : MarkFiber F (Φ v) 1 :=
      ⟨σ.toRingHom, (RingHom.ext fun r => σ.commutes r).trans hv.symm, by simp⟩
    exact congrArg Subtype.val ((markEquiv h v 1).apply_symm_apply ρ)
  refine Finset.prod_bij' (fun u hu => ⟨Φ u, fun r => ?_⟩) (fun σ _ => .mk σ) ?_ ?_ ?_
    (fun σ _ => AlgHom.toRingHom_injective (hc σ)) ?_
  · have hw := (Finset.mem_filter.mp hu).2
    exact RingHom.congr_fun ((h.chosen u).trans (congrArg Φ hw)) r
  · simp
  · intro σ _
    have he : σ.toRingHom.comp (algebraMap F E) = Φ w := RingHom.ext fun r => σ.commutes r
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [comap_mk]; exact (congrArg InfinitePlace.mk he).trans (mk_Φ w)⟩
  · intro u _
    exact mk_Φ u
  · intro u _
    rfl

theorem TypeExtends.product_one (h : TypeExtends (algebraMap F E))
    {x : E} (hn : Algebra.norm F x = 1) : ∏ u : InfinitePlace E, Φ u x = 1 := by
  rw [← Finset.prod_fiberwise Finset.univ (fun u : InfinitePlace E => u.comap (algebraMap F E))]
  exact Finset.prod_eq_one fun w _ => by rw [h.product_over_place, hn, map_one]

theorem unit_of_torsion {n : ℕ} [NeZero n] (h : TypeExtends (algebraMap F E))
    {ζ : E} (hz : IsPrimitiveRoot ζ n) (hn : Algebra.norm F (1 + ζ) = 1)
    {y : E} (hy : y ^ n = 1) :
    ∃ δ : (𝓞 E)ˣ, ∏ w : InfinitePlace E, Φ w (δ : E) = 1 ∧ y * star (δ : E) = δ := by
  obtain ⟨r, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hy
  let v : 𝓞 E := 1 + hz.toInteger
  have hv : (v : E) = 1 + ζ := rfl
  have hu : IsUnit v := by
    rw [← NumberField.RingOfIntegers.isUnit_norm F, show NumberField.RingOfIntegers.norm F v = 1 from
      RingOfIntegers.ext hn]
    exact isUnit_one
  have he : ((hu.unit ^ r : (𝓞 E)ˣ) : E) = (1 + ζ) ^ r := by simp [hv]
  have hstar : star ζ = ζ⁻¹ := conjugation_root (NeZero.pos _) hz
  have hmul : ζ * star (1 + ζ) = 1 + ζ := by
    rw [star_add, star_one, hstar, mul_add, mul_one, mul_inv_cancel₀ (hz.ne_zero (NeZero.ne _)),
      add_comm]
  refine ⟨hu.unit ^ r, ?_, ?_⟩
  · simp only [he, map_pow, Finset.prod_pow, h.product_one hn, one_pow]
  · rw [he, star_pow, ← mul_pow, hmul]

namespace RefinedBottom
open Scales
variable {d : BottomData K F} (b : RefinedBottom d)

/-- The exact unit certificate for the extension of the prescribed phase. -/
theorem unit_certificate (x : ℕ) [IsCyclotomicExtension {q b.Q x} F E]
    (h : TypeExtends (algebraMap F E)) (y : E) (hy : IsOfFinOrder y) :
    ∃ δ : (𝓞 E)ˣ, ∏ w : InfinitePlace E, Φ w (δ : E) = 1 ∧ y * star (δ : E) = δ := by
  have : NeZero (q b.Q x) := ⟨(q_pos b.Q_pos x).ne'⟩
  obtain ⟨ζ, hz, hn⟩ := b.exists_norm_one_root (E := E) x
  exact unit_of_torsion h hz hn (torsion_pow_eq_one hz
    (adjoin_primitive_root_eq_top (A := F) hz)
    (d.abelian.trans (b.base_dvd.trans (dvd_mul_right _ _)))
    (even_iff_two_dvd.mpr (b.two_dvd.trans (dvd_mul_right _ _))) hy)

/-- A unitary Hecke character with the specified phase, conjugation law
and value −1 on uniformizers of conjugation-fixed places. -/
theorem splitting_character (x : ℕ) [IsCyclotomicExtension {q b.Q x} F E]
    (h : TypeExtends (algebraMap F E)) :
    ∃ χ : SplittingChar E, ∀ w : FinPlace E, star w = w → χ.υ.atUniformizer w = -1 := by
  have : StablyUnramified E := b.stably_unramified x
  obtain ⟨χ⟩ := nonempty_splittingChar (b.unit_certificate x h)
  exact ⟨χ, Cohomology.upsilon_atUniformizer_eq_neg_one⟩

end RefinedBottom
end Colmez
