import ColmezArithmetic.RankGenerator
import New.UpperBound.Objects.LiftLawsModuloN

/-!
# The half of the terminal prime selected by the weight

At a completely split prime there is exactly one p-adic embedding
above each place. The weight embeddings therefore select the opposite
half to the CM type, independently of the factor of the norm generator.
-/
noncomputable section
open New NumberField Finset Valued
open scoped Classical
namespace Colmez.Terminal
variable {E : Type} [Field E] [CMType E] {N : ℕ} [hp : Fact N.Prime]

theorem unique_at_place (hs : SplitsCompletely E N) (w : FinPlace E)
    (hw : (N : 𝓞 E) ∈ w.asIdeal) :
    ∃! e : E →+* PadicAlgCl N, placeOfEmb e = w := by
  have hh := card_filter_placeOfEmb_eq_localDeg E ((mem_finPlacesAbove_iff hp.out).mpr hw)
  rw [hs.localDeg_eq_one hw] at hh
  obtain ⟨e,he⟩ := card_eq_one.mp hh
  have iff (a : E →ₐ[ℚ] PadicAlgCl N) : placeOfEmb a.toRingHom = w ↔ a = e := by
    have h := Finset.ext_iff.mp he a
    simpa only [mem_filter,mem_univ,true_and,mem_singleton] using h
  exact ⟨e.toRingHom,(iff e).mpr rfl,fun a ha =>
    congrArg AlgHom.toRingHom ((iff a.toRatAlgHom).mp ha)⟩

theorem place_injective (hs : SplitsCompletely E N) :
    Function.Injective (fun e : E →+* PadicAlgCl N => placeOfEmb e) := by
  intro x y h
  exact (unique_at_place hs _ (natCast_mem_placeOfEmb y)).unique h rfl

variable (E) (ι : ℂ ≃+* PadicAlgCl N)

def weightPlaces : Finset (FinPlace E) :=
  univ.image fun v : InfinitePlace E => placeOfEmb (weightEmbedding ι.toRingHom v)

variable {E}

theorem weight_place (v : InfinitePlace E) :
    placeOfEmb (weightEmbedding ι.toRingHom v) = star (placeOfEmb (ι.toRingHom.comp (Φ v))) :=
  placeOfEmb_comp_star _

theorem weight_not_conjugate (hs : SplitsCompletely E N) (v u : InfinitePlace E) :
    placeOfEmb (weightEmbedding ι.toRingHom v) ≠ placeOfEmb (ι.toRingHom.comp (Φ u)) := by
  intro he
  have h := place_injective hs he
  have he' : ComplexEmbedding.conjugate (Φ v) = Φ u := by
    ext x
    have hx := ι.injective (DFunLike.congr_fun h x)
    change Φ v (star x) = Φ u x at hx
    rw [map_star_complex] at hx
    exact hx
  have hv : v = u := by
    rw [← mk_Φ v,← mk_Φ u,InfinitePlace.mk_eq_iff]
    exact .inr he'
  subst u
  exact IsTotallyComplex.complexEmbedding_not_isReal (Φ v) (ComplexEmbedding.isReal_iff.mpr he')

theorem weight_card (hs : SplitsCompletely E N) :
    (weightPlaces E ι).card = Fintype.card (InfinitePlace E) := by
  rw [weightPlaces,card_image_of_injective,card_univ]
  intro v u he
  dsimp only at he
  rw [weight_place,weight_place,star_inj] at he
  have h := place_injective hs he
  have h' : Φ v = Φ u := RingHom.ext fun z => ι.injective (DFunLike.congr_fun h z)
  exact (mk_Φ v).symm.trans ((congrArg InfinitePlace.mk h').trans (mk_Φ u))

theorem weight_mem {w : FinPlace E} (hw : w ∈ weightPlaces E ι) :
    (N : 𝓞 E) ∈ w.asIdeal := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hw
  exact natCast_mem_placeOfEmb _

theorem weight_split (hs : SplitsCompletely E N) : IsSplitLevel (weightPlaces E ι) N where
  star_notMem w hw := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp hw
    intro h
    obtain ⟨u,_,he⟩ := mem_image.mp h
    rw [weight_place ι v,star_star] at he
    exact weight_not_conjugate ι hs u v he
  q_eq _ hw := hs.q_eq (weight_mem ι hw)
  v_natCast _ hw := by
    simpa [← v_algebraMap_eq_intValuation] using hs.intValuation_natCast (weight_mem ι hw)
  natCast_mem_iff w := by
    constructor
    · intro hw
      obtain ⟨e,he,_⟩ := unique_at_place hs w hw
      let a := ι.symm.toRingHom.comp e
      let v := InfinitePlace.mk a
      have hu : ι.toRingHom.comp a = e := RingHom.ext fun _ => ι.apply_symm_apply _
      rw [← he,← hu]
      rcases InfinitePlace.mk_eq_iff.mp (show InfinitePlace.mk (Φ v) = InfinitePlace.mk a
        from mk_Φ v) with h|h
      · right
        exact mem_image.mpr ⟨v,mem_univ _,by rw [weight_place,h]⟩
      · left
        refine mem_image.mpr ⟨v,mem_univ _,congrArg placeOfEmb ?_⟩
        ext x
        change ι (Φ v (star x)) = ι (a x)
        rw [map_star_complex,← h]
        rfl
    · rintro (h|h)
      · exact weight_mem ι h
      · simpa [mem_star_place] using weight_mem ι h

end Colmez.Terminal
