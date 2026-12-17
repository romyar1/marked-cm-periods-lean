import ColmezArithmetic.RankFillingChart
import Lib.General.Algebra.LevelModulus

/-!
# The residue group of a filling at the chosen modulus

We reduce a matrix modulo each chosen place. Injectivity is the matrix
Chinese remainder theorem. Surjectivity follows by lifting a prescribed
family at mutually nonconjugate places in the compact unitary group.
The resulting isomorphism permits arbitrary relabelling of the rows.
-/

noncomputable section
open New New.Space New.Filling NumberField Matrix
open scoped Classical

namespace Colmez.RankFilling
variable {E ι : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    {𝔰 : Shape} (S : Filling E 𝔰) (𝔪 : Modulus E)

abbrev Places := Σ i : Fin 2, S.chosenPlaces i
abbrev place (p : Places S) : FinPlace E := p.2.val

def IdealMatch : Prop := 𝔪.ideal = ∏ p : Places S, (place S p).asIdeal

variable {S 𝔪} (h : IdealMatch S 𝔪)

def restrictGL (h : IdealMatch S 𝔪) :
    GL ι 𝔪.ResidueRing →* ∀ p : Places S, GL ι (ResField (place S p)) :=
  MonoidHom.pi fun p ↦ GeneralLinearGroup.map
    (New.Rows.modulusResidue 𝔪 (Modulus.mem_places_of_ideal_eq_prod (u := place S) h p))

theorem restrictGL_reduction (k : stdLevel E ι) :
    restrictGL h (𝔪.reductionGL k) = stdLevel.reduceFamily (place S) k := by
  funext p
  apply Units.ext
  exact New.Rows.reductionGL_map_modulusResidue 𝔪
    (Modulus.mem_places_of_ideal_eq_prod (u := place S) h p) k

theorem restrictGL_bijective : Function.Bijective (restrictGL (ι := ι) h) := by
  constructor
  · intro a b hab
    refine Units.ext ((Modulus.matrix_eq_iff_map_modulusResidue_eq
      (u := place S) S.chosenPlaces_injective h).mpr (fun p ↦ ?_))
    exact congrArg Units.val (congrFun hab p)
  · intro f
    have : IsConjApart (place S) := by
      refine ⟨S.chosenPlaces_injective, fun i j hij ↦ ?_⟩
      exact S.star_notMem_chosenPlaces i.2.prop (show star (place S i) ∈ S.chosenPlaces j.1 by
        rw [hij]; exact j.2.prop)
    obtain ⟨k, -, hk⟩ := exists_reduceFamily_eq (w := place S) f
    exact ⟨𝔪.reductionGL k, (restrictGL_reduction h k).trans hk⟩

variable (S) in
def relabel (e : 𝔰.BesselIndex ≃ ι) :
    S.ResidueGL ≃* ∀ p : Places S, GL ι (ResField (place S p)) where
  toFun t p := reindexGL e (t p.1 p.2)
  invFun f i v := (reindexGL e).symm (f ⟨i,v⟩)
  left_inv t := by funext i v; exact (reindexGL e).symm_apply_apply _
  right_inv f := by funext p; exact (reindexGL e).apply_symm_apply _
  map_mul' t u := by funext p; exact map_mul (reindexGL e) _ _

def residueEquiv (h : IdealMatch S 𝔪) (e : 𝔰.BesselIndex ≃ ι) :
    S.ResidueGL ≃* GL ι 𝔪.ResidueRing :=
  (relabel S e).trans (MulEquiv.ofBijective (restrictGL h) (restrictGL_bijective h)).symm

theorem residueEquiv_iff (e : 𝔰.BesselIndex ≃ ι) (k : stdLevel E ι) (t : S.ResidueGL) :
    𝔪.reductionGL k = residueEquiv h e t ↔
      stdLevel.reduceFamily (place S) k = relabel S e t := by
  rw [← (restrictGL_bijective h).injective.eq_iff, restrictGL_reduction]
  exact iff_of_eq (congrArg (_ = ·) ((MulEquiv.ofBijective
    (restrictGL h) (restrictGL_bijective h)).apply_symm_apply (relabel S e t)))

theorem principal_eq (h : IdealMatch S 𝔪) :
    𝔪.levelOfSubgroup (n := ι) ⊥ = levelOf (place S) ⊥ := by
  have hker : (𝔪.reductionGL (n := ι)).ker = (stdLevel.reduceFamily (n := ι) (place S)).ker := by
    ext k
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker,
      ← (restrictGL_bijective h).injective.eq_iff, map_one, restrictGL_reduction]
  rw [levelOf, Modulus.levelOfSubgroup, MonoidHom.comap_bot, MonoidHom.comap_bot, hker]

end Colmez.RankFilling
