import ColmezArithmetic.GoodLocalMap
import ColmezArithmetic.GoodResidueOrbit

/-!
# Global representatives of prescribed local residue classes
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField IsLocalRing
open scoped Classical

attribute [local instance] periodPrime
variable {E : Type} [Field E] [NumberField E]
    (p : Nat.Primes) (φ : E →+* PadicAlgCl p.val)

private theorem lift_from_residue {D : Type} [Field D] (r : 𝓞 E →+* D)
    (hr : ∀ z ∈ (placeOfEmb φ).asIdeal, r z = 0)
    {u : D} (hu : u ^ (p.val ^ (placeOfEmb φ).asIdeal.inertiaDeg ℤ) = u) :
    ∃ z : 𝓞 E, r z = u := by
  let w := placeOfEmb φ
  have := padic_place_liesOver φ
  let := Ideal.Quotient.field w.asIdeal
  let := Fintype.ofFinite (𝓞 E ⧸ w.asIdeal)
  let r' : 𝓞 E ⧸ w.asIdeal →+* D := Ideal.Quotient.lift _ r hr
  have hc : p.val ^ w.asIdeal.inertiaDeg ℤ = Fintype.card (𝓞 E ⧸ w.asIdeal) := by
    rw [Ideal.pow_inertiaDeg,Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have he : u ^ Fintype.card (𝓞 E ⧸ w.asIdeal) = u := by rw [← hc]; exact hu
  obtain ⟨a,ha⟩ := lift_fixed_point r' he
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨x,(congrArg r' hx).trans ha⟩

theorem liftTeich_value {y : valRingCp p.val}
    (hy : y ^ (p.val ^ (placeOfEmb φ).asIdeal.inertiaDeg ℤ) = y) :
    ∃ x : 𝓞 E, reductionAt p φ x = residue (valRingCp p.val) y := by
  refine lift_from_residue p φ (reductionAt p φ)
    (fun z hz => (reductionAt_zero p φ z).mpr hz) ?_
  rw [← map_pow,hy]

theorem place_frobenius {ψ : E →+* PadicAlgCl p.val} (h : placeOfEmb ψ = placeOfEmb φ) :
    ∃ n : Fin ((placeOfEmb φ).asIdeal.inertiaDeg ℤ),
      ∀ x : 𝓞 E, reductionAt p ψ x = reductionAt p φ x ^ (p.val ^ n.val) := by
  let w := placeOfEmb φ
  have := padic_place_liesOver φ
  let := Ideal.Quotient.field w.asIdeal
  let := Fintype.ofFinite (𝓞 E ⧸ w.asIdeal)
  have hc : p.val ^ w.asIdeal.inertiaDeg ℤ = Fintype.card (𝓞 E ⧸ w.asIdeal) := by
    rw [Ideal.pow_inertiaDeg,Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  obtain ⟨n,hn⟩ := finite_field_orbit p.val (residueEmbedding p φ w rfl)
    (residueEmbedding p ψ w h) hc
  exact ⟨n,fun x => hn (Ideal.Quotient.mk w.asIdeal x)⟩

theorem simultaneous_lift {I : Type} [Fintype I] (v : I → FinPlace E) (i : I)
    (x : 𝓞 E) : ∃ z : 𝓞 E, z - x ∈ (v i).asIdeal ∧
      ∀ j, v j ≠ v i → z ∈ (v j).asIdeal := by
  let S := Finset.univ.image v
  let f : S → Ideal (𝓞 E) := fun w => w.val.asIdeal
  have hc : Pairwise (Function.onFun IsCoprime f) :=
    fun a b h => Ideal.isCoprime_of_isMaximal (I := a.val.asIdeal) (J := b.val.asIdeal)
      (fun he => h (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext he)))
  obtain ⟨z,hz⟩ := Ideal.exists_forall_sub_mem_ideal hc (fun w => if w.val = v i then x else 0)
  have he (j : I) : z - (if v j = v i then x else 0) ∈ (v j).asIdeal :=
    hz ⟨v j,Finset.mem_image_of_mem v (Finset.mem_univ j)⟩
  exact ⟨z,by simpa using he i,fun j hj => by simpa [hj] using he j⟩

end Colmez.Local.Good
