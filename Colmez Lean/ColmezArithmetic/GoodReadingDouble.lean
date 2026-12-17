import ColmezArithmetic.GoodReadingTransport
import ColmezArithmetic.GoodReadingMap
import ColmezArithmetic.GoodPointSum
import ColmezArithmetic.GoodRescale

/-!
# Doubling of the transported exponential on the scheme
-/

noncomputable section
namespace Colmez.Local.FrameReading

open New MvPowerSeries SmoothChart Ordinary CategoryTheory AlgebraicGeometry CommRingCat
  SeriesPoint Good

variable {I T : Type} [Fintype T] {p : ℕ} [Fact p.Prime] {B : CommRingCat}
    {A : Over (Spec B)} [AddObj A] {b : B ⟶ of (valRingCp p)}
    (ξ : ℂ ≃+* ℂ_[p]) {u : T → MvPowerSeries I ℂ_[p]} (hu : ∀ i, (u i).constantCoeff = 0)
    {D : T → MvPowerSeries T (valRingCp p)}

theorem expand_double (h₀ : ∀ i, (D i).constantCoeff = 0)
    (hd : ∀ i, (seriesToCp (D i)).subst u = rescale (fun _ => (2 : ℂ_[p])) (u i))
    (G : MvPowerSeries T (valRingCp p)) :
    expand hu (G.subst D) = rescale (fun _ => (2 : ℂ_[p])) (expand hu G) := by
  have hm : seriesToCp (G.subst D) =
      (seriesToCp G).subst (fun i => seriesToCp (D i)) :=
    MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero h₀) G
  have hh : HasSubst (fun i => seriesToCp (D i)) :=
    hasSubst_of_constantCoeff_zero (fun i => by simp [seriesToCp,h₀])
  rw [expand_apply,expand_apply,hm,subst_comp_subst_apply hh
    (hasSubst_of_constantCoeff_zero hu),Good.rescale_subst hu]
  simp only [hd]

theorem complex_double (h₀ : ∀ i, (D i).constantCoeff = 0)
    (hd : ∀ i, (seriesToCp (D i)).subst u = rescale (fun _ => (2 : ℂ_[p])) (u i)) :
    (toComplex ξ hu).comp (substAlgHom (hasSubst_of_constantCoeff_zero h₀)).toRingHom =
      (rescale (fun _ => (2 : ℂ))).comp (toComplex ξ hu) := by
  apply RingHom.ext
  intro F
  change MvPowerSeries.map ξ.symm.toRingHom (expand hu ((substAlgHom _) F)) = _
  rw [substAlgHom_apply,expand_double hu h₀ hd,map_rescale]
  have he : scalars ξ.symm.toRingHom (fun _ : I => (2 : ℂ_[p])) = fun _ => (2 : ℂ) := by
    funext i
    exact map_ofNat _ 2
  rw [he]
  rfl

private theorem spec_comp {R S U : Type} [CommRing R] [CommRing S] [CommRing U]
    (f : R →+* S) (g : S →+* U) :
    specMap g ≫ specMap f = specMap (g.comp f) :=
  (Spec.map_comp (ofHom f) (ofHom g)).symm


private theorem chart_double (Q : Chart b A T) :
    specMap (substAlgHom (hasSubst_of_constantCoeff_zero Q.double_zero)).toRingHom ≫ Q.universal.left =
      Q.universal.left ≫ (2 • 𝟙 A).left := by
  change (SeriesPoint.change b Q.doubleSeries Q.double_zero ≫ Q.universal).left =
    (Q.universal ≫ (2 • 𝟙 A)).left
  rw [AddMonObj.comp_nsmul,Category.comp_id,two_nsmul]
  exact congrArg CommaMorphism.left (Q.recover (Q.universal_based.add Q.universal_based))

private theorem commute {R S : Type} [CommRing R] [CommRing S] {Y : Scheme.{0}}
    (u : R →+* S) (f : R →+* R) (g : S →+* S) (t : Spec (of R) ⟶ Y) (D : Y ⟶ Y)
    (hu : u.comp f = g.comp u) (ht : specMap f ≫ t = t ≫ D) :
    specMap g ≫ specMap u ≫ t = (specMap u ≫ t) ≫ D := by
  rw [← Category.assoc,spec_comp,← hu,← spec_comp,Category.assoc,ht,Category.assoc]

theorem transported_double (Q : Chart b A T)
    (hd : ∀ i, (seriesToCp (Q.doubleSeries i)).subst u =
      rescale (fun _ => (2 : ℂ_[p])) (u i)) :
    specMap (rescale (fun _ => (2 : ℂ))) ≫ (transported ξ hu Q.universal).left =
      (transported ξ hu Q.universal).left ≫ (2 • 𝟙 A).left :=
  commute (toComplex ξ hu) _ _ Q.universal.left _ (complex_double ξ hu Q.double_zero hd)
    (chart_double Q)

end Colmez.Local.FrameReading
