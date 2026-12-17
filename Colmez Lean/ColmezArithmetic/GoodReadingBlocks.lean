import ColmezArithmetic.GoodReading

/-!
# A single match of formal points gives the three independently varying copies
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat

variable {I T : Type} [Fintype I] [Fintype T] {p : ℕ} [Fact p.Prime]
    {X : Scheme.{0}} {u : T → MvPowerSeries I ℂ_[p]}
    (hu : ∀ i, (u i).constantCoeff = 0) (ξ : ℂ →+* ℂ_[p])
    {R S : Type} [CommRing R] [CommRing S]

def inBlock (R I : Type) [CommRing R] [Fintype I] (k : Fin 3) :
    MvPowerSeries I R →+* MvPowerSeries (Triple I) R :=
  (substAlgHom (block_subst k)).toRingHom

theorem inBlock_apply (k : Fin 3) (F : MvPowerSeries I R) :
    inBlock R I k F = F.subst (block k) := substAlgHom_apply (block_subst k) _

theorem map_inBlock (f : R →+* S) (k : Fin 3) (F : MvPowerSeries I R) :
    MvPowerSeries.map f (inBlock R I k F) = inBlock S I k (MvPowerSeries.map f F) := by
  rw [inBlock_apply,inBlock_apply,MvPowerSeries.map_subst (block_subst k)]
  simp [block]
  rfl

theorem expand_inBlock (k : Fin 3) (F : MvPowerSeries T (valRingCp p)) :
    expand (triple_zero hu) (inBlock (valRingCp p) T k F) =
      inBlock ℂ_[p] I k (expand hu F) := by
  rw [expand_apply,expand_apply,seriesToCp,map_inBlock,inBlock_apply,inBlock_apply,
    subst_comp_subst_apply (block_subst k) (hasSubst_of_constantCoeff_zero (triple_zero hu)),
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hu) (block_subst k)]
  congr 1
  funext i
  rw [block,subst_X (hasSubst_of_constantCoeff_zero (triple_zero hu))]
  rfl

private theorem spec_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) :
    specMap g ≫ specMap f = specMap (g.comp f) :=
  (Spec.map_comp (ofHom f) (ofHom g)).symm

variable {hu ξ} {q : Spec (of (MvPowerSeries I ℂ)) ⟶ X}
    {t : Spec (of (MvPowerSeries T (valRingCp p))) ⟶ X}

theorem Matched.block (h : Matched hu ξ q t) (k : Fin 3) :
    Matched (triple_zero hu) ξ (specMap (inBlock ℂ I k) ≫ q)
      (specMap (inBlock (valRingCp p) T k) ≫ t) := by
  have hc : (MvPowerSeries.map ξ).comp (inBlock ℂ I k) =
      (inBlock ℂ_[p] I k).comp (MvPowerSeries.map ξ) := RingHom.ext (map_inBlock ξ k)
  have hi : (expand (triple_zero hu)).comp (inBlock (valRingCp p) T k) =
      (inBlock ℂ_[p] I k).comp (expand hu) := RingHom.ext (expand_inBlock hu k)
  unfold Matched at *
  rw [← Category.assoc,spec_comp,hc,← spec_comp,Category.assoc,h,← Category.assoc,
    spec_comp,← hi,← spec_comp,Category.assoc]

end Colmez.Local.FrameReading
