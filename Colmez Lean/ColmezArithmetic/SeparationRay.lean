import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import DedekindZetaZeroFree.Arithmetic.RayClasses.Character

/-!
# From ray class groups to ideal characters

We use Tau Ceti's integral representatives and generator criterion to
construct the ideal characters of DedekindZetaZeroFree. The exact finite
modulus is retained even when the infinite part is enlarged to include
all real places.
-/

noncomputable section
open NumberField TauCeti.GlobalNumberFields
open scoped Classical
namespace Colmez.Ray
variable {F : Type} [Field F] [NumberField F]
  {m : Modulus F} (θ : RayClassGroup m →* ℂ)

set_option maxHeartbeats 650000 in
/-- Extend the character by zero off the prime-to-modulus monoid. -/
def ideal : Ideal (𝓞 F) →* ℂ where
  toFun I := if h : I ∈ integralIdealsPrimeTo m then θ (idealClass m ⟨I,h⟩) else 0
  map_one' := by
    rw [dite_eq_left (integralIdealsPrimeTo m).one_mem]
    exact (map_one (θ.comp (idealClass m)))
  map_mul' I J := by
    have he : I * J ∈ integralIdealsPrimeTo m ↔
        I ∈ integralIdealsPrimeTo m ∧ J ∈ integralIdealsPrimeTo m := by
      simp only [Modulus.mem_integralIdealsPrimeTo, Modulus.IsCoprimeTo, Ideal.isPrimeTo_mul_iff]
    by_cases hI : I ∈ integralIdealsPrimeTo m
    · by_cases hJ : J ∈ integralIdealsPrimeTo m
      · rw [dite_eq_left (he.mpr ⟨hI,hJ⟩), dite_eq_left hI, dite_eq_left hJ]
        have eq : (⟨I * J,he.mpr ⟨hI,hJ⟩⟩ : integralIdealsPrimeTo m) =
            (⟨I,hI⟩ : integralIdealsPrimeTo m) * ⟨J,hJ⟩ := Subtype.ext rfl
        rw [eq,idealClass_mul,map_mul]
      rw [dite_eq_right (fun h => hJ (he.mp h).2), dite_eq_right hJ, mul_zero]
    rw [dite_eq_right (fun h => hI (he.mp h).1), dite_eq_right hI, zero_mul]

theorem ideal_apply (I : integralIdealsPrimeTo m) :
    ideal θ I = θ (idealClass m I) := by
  change (if h : (I : Ideal (𝓞 F)) ∈ integralIdealsPrimeTo m then
    θ (idealClass m ⟨I,h⟩) else 0) = _
  rw [dite_eq_left I.prop]

theorem ideal_zero_iff (I : Ideal (𝓞 F)) :
    ideal θ I = 0 ↔ I = ⊥ ∨ I ⊔ m.finitePart ≠ ⊤ := by
  have he : I ∈ integralIdealsPrimeTo m ↔ I ≠ ⊥ ∧ I ⊔ m.finitePart = ⊤ :=
    Modulus.mem_integralIdealsPrimeTo.trans Modulus.isCoprimeTo_iff_sup_eq_top
  by_cases hI : I ∈ integralIdealsPrimeTo m
  · rw [show ideal θ I = _ from ideal_apply θ ⟨I,hI⟩]
    exact iff_of_false (IsUnit.ne_zero (Group.isUnit _ |>.map θ))
      (not_or.mpr ⟨(he.mp hI).1,not_not.mpr (he.mp hI).2⟩)
  change (if h : I ∈ integralIdealsPrimeTo m then θ (idealClass m ⟨I,h⟩) else 0) = 0 ↔ _
  rw [dite_eq_right hI]
  exact iff_of_true rfl (by rw [he] at hI; tauto)

def character : DedekindZetaZeroFree.RayClassCharacter F m.finitePart where
  toFun := ideal θ
  map_mul' := map_mul _
  map_top' := by rw [← Ideal.one_eq_top, map_one]
  eq_zero_iff' := ideal_zero_iff θ
  map_span' α hα ha hp := by
    have h : Ideal.span {α} ∈ integralIdealsPrimeTo m := by
      rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]
      exact ⟨mt Ideal.span_singleton_eq_bot.mp hα,(Ideal.eq_top_iff_one _).mpr
        (Submodule.mem_sup.mpr ⟨α,Ideal.subset_span (Set.mem_singleton _),
          -(α-1),m.finitePart.neg_mem ha,by abel⟩)⟩
    let I : integralIdealsPrimeTo m := ⟨Ideal.span {α},h⟩
    have he : idealClass m I = 1 :=
      (idealClass_eq_one_iff_exists_generator I).mpr ⟨α,ha,fun w _ => hp _,rfl⟩
    exact (ideal_apply θ I).trans (by rw [he,map_one])

/-- The full real part, irrespective of which archimedean places ramify. -/
def narrow (f : Ideal (𝓞 F)) (hf : f ≠ ⊥) : Modulus F := ⟨f,hf,Finset.univ⟩

omit [NumberField F] in
theorem real_positive {x : F} (h : ∀ w : InfinitePlace F, ∀ hw : w.IsReal,
    0 < InfinitePlace.embedding_of_isReal hw x) (φ : F →+* ℝ) : 0 < φ x := by
  let ψ := Complex.ofRealHom.comp φ
  have hp : ComplexEmbedding.IsReal ψ := by
    rw [ComplexEmbedding.isReal_iff]
    ext z
    simp [ψ,ComplexEmbedding.conjugate]
  have hw := InfinitePlace.isReal_mk_iff.mpr hp
  have he : InfinitePlace.embedding_of_isReal hw x = φ x := by
    apply Complex.ofReal_injective
    rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hp]
    rfl
  exact he ▸ h _ hw

theorem primitive {f : Ideal (𝓞 F)} {hf : f ≠ ⊥} (η : RayClassGroup (narrow f hf) →* ℂ)
    (h : ∀ (d : Ideal (𝓞 F)) (_hd : f < d) (hd0 : d ≠ ⊥)
      (hdiv : narrow d hd0 ∣ narrow f hf), ¬ (classMap hdiv).ker ≤ η.ker) :
    (character η).IsPrimitive := by
  intro d hd
  have hd0 : d ≠ ⊥ := ne_bot_of_gt hd
  have hdiv : narrow d hd0 ∣ narrow f hf :=
    Modulus.dvd_iff.mpr ⟨Ideal.dvd_iff_le.mpr hd.le,Finset.Subset.refl _⟩
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (h d hd hd0 hdiv)
  obtain ⟨I,rfl⟩ := idealClass_surjective _ z
  change classMap hdiv (idealClass _ I) = 1 at hz
  rw [classMap_idealClass] at hz
  obtain ⟨α,ha,hp,hI⟩ := (idealClass_eq_one_iff_exists_generator _).mp hz
  change (I : Ideal (𝓞 F)) = Ideal.span {α} at hI
  obtain ⟨hne,hs⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp
    (Modulus.mem_integralIdealsPrimeTo.mp I.prop)
  refine ⟨α,fun hα => hne (hI.trans (Ideal.span_singleton_eq_bot.mpr hα)),ha,
    real_positive (fun w hw => hp ⟨w,hw⟩ (Finset.mem_univ _)),?_,?_⟩
  · rw [← hI]
    exact hs
  rw [← hI]
  change ideal η I ≠ 1
  rw [ideal_apply]
  exact hz'

end Colmez.Ray
