import ColmezArithmetic.SeparationWeilInverseIdeal
import ColmezArithmetic.SeparationVacuumEndomorphism
import ColmezArithmetic.GraphFibre

/-!
# Rational stage symmetries on the initial complex torus

The chosen half-ideal need not be invariant under the automorphism.
Multiplying by the image of any nonzero element of its inverse clears
the denominators. Algebraization then applies to the resulting map.
-/
noncomputable section
open New New.Variety NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical ComplexConjugate
namespace Colmez.MarkedWeil
open Vacuum
variable {F E : Type} [Field F] [Field E] [CMType E] [Algebra F E]
    {r : 𝓞 E} {m : ℕ} (W : MarkedWeil r m) (g : E ≃ₐ[F] E)

theorem permutes (hj : g W.data.j = W.data.j) (v : InfinitePlace E) :
    Φ (InfinitePlace.mk ((Φ v).comp g.toRingHom)) = (Φ v).comp g.toRingHom := by
  let a := (Φ v).comp g.toRingHom
  let w := InfinitePlace.mk a
  rcases InfinitePlace.mk_eq_iff.mp (show InfinitePlace.mk (Φ w) = InfinitePlace.mk a
    from mk_Φ w) with h|h
  · exact h
  · have hp : 0 < (a W.data.j).im := by
      change 0 < (Φ v (g W.data.j)).im
      rw [hj]
      exact W.data.im_pos v
    have hn := W.data.im_pos w
    have he : conj (Φ w W.data.j) = a W.data.j := RingHom.congr_fun h _
    rw [← he,Complex.conj_im] at hp
    linarith

def onAxes (W : MarkedWeil r m) (g : E ≃ₐ[F] E) (c : E) : TorusSpace E →L[ℂ] TorusSpace E :=
  letI := W.data
  ContinuousLinearMap.pi fun i =>
    let w := InfinitePlace.mk ((Φ i.1).comp g.toRingHom)
    ((Φ i.1 c * (WeilData.scaleIdele E : 𝔸 E).1 w) / (WeilData.scaleIdele E : 𝔸 E).1 i.1) •
      ContinuousLinearMap.proj (w,i.2)

theorem onAxes_image (hj : g W.data.j = W.data.j) (c : E) (γ : Unit → E) :
    letI := W.data
    W.onAxes g c (realImage γ) = realImage (fun i => c * g (γ i)) := by
  let := W.data
  funext i
  let w := InfinitePlace.mk ((Φ i.1).comp g.toRingHom)
  change (Φ i.1 c * (WeilData.scaleIdele E : 𝔸 E).1 w / (WeilData.scaleIdele E : 𝔸 E).1 i.1) *
    realImage γ (w,i.2) = _
  rw [realImage_apply,realImage_apply,map_mul]
  have he : Φ w (γ i.2) = Φ i.1 (g (γ i.2)) := RingHom.congr_fun (W.permutes g hj i.1) _
  rw [he]
  have hn := scaleIdele_fst_ne_zero w
  have hn' := scaleIdele_fst_ne_zero i.1
  field_simp

theorem clears (hj : g W.data.j = W.data.j) :
    letI := W.data
    ∃ c : E, c ≠ 0 ∧ ∀ z ∈ realLattice E Unit, W.onAxes g c z ∈ realLattice E Unit := by
  let := W.data
  obtain ⟨a,ha,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot W.nonzero
  refine ⟨g (a : E),(map_ne_zero g).mpr (by exact_mod_cast h₀),?_⟩
  intro z hz
  obtain ⟨γ,hγ,rfl⟩ := mem_realLattice.mp hz
  rw [W.onAxes_image g hj]
  refine mem_realLattice.mpr ⟨_,(W.lattice_integral _).mpr ?_,rfl⟩
  intro d _
  have hi := (W.lattice_integral γ).mp hγ a ha
  rw [← map_mul]
  exact d.isIntegral_coe.mul (hi.map (g.restrictScalars ℤ).toAlgHom)

set_option maxHeartbeats 1150000 in
theorem period_endomorphism (hj : g W.data.j = W.data.j)
    {X : Over (Spec (of ℂ))} [IsAbelianScheme X] (hX : CMExponential.Projective X)
    (U : Uniformisation X (TorusSpace E)) (hU : letI := W.data; U.lattice = realLattice E Unit) :
    letI := W.data
    ∃ (c : E) (f : X ⟶ X), c ≠ 0 ∧ IsAdditive f ∧ ∀ y : E,
      U.expMap (realImage (fun _ : Unit => y)) ≫ f =
        U.expMap (realImage (fun _ : Unit => c * g y)) := by
  let := W.data
  obtain ⟨c,hc,h⟩ := W.clears g hj
  obtain ⟨J,hJ,L,emb,law⟩ := hX
  have hp : ∀ z ∈ U.lattice, W.onAxes g c z ∈ U.lattice := by rwa [hU]
  obtain ⟨f,⟨hf,he⟩,_⟩ := ERH.VacuumDescent.CubicalFibreModel.existsUnique_hom_of_periodMap
    U U (W.onAxes g c) hp emb law emb law
  refine ⟨c,f,hc,hf,fun y => ?_⟩
  rw [he,W.onAxes_image g hj]

end Colmez.MarkedWeil
