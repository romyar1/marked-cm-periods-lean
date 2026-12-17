import ColmezArithmetic.SeparationWeilAppell
import ColmezArithmetic.SeparationWeilRiemann
import ColmezArithmetic.SeparationWeilDivision

/-!
# Constructing the Gaussian frame in a conjugate fibre

The arithmetic line supplies an Appell–Humbert frame. Its alternating
form is determined by the comparisons on division pairs, which agree
with the transported finite alternating character.
-/
noncomputable section
open New New.Variety New.Space New.Arakelov New.stdLattice NumberField CategoryTheory
open AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open WeilComparison Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] (C : H.Chart σ E) (ρ : ℂ ≃+* ℂ) [WeilData (Fibre E ρ)]
    (C' : H.Chart ((ρ : ℂ →+* ℂ).comp σ) (Fibre E ρ))
    (R : AnalyticFrame (fun z => (C.e z).left) H.bundle)

set_option maxHeartbeats 2200000 in
theorem conjugate_metric (hc : C.Covers) (hc' : C'.Covers) (act : C.Equivariant)
    (act' : C'.Equivariant) (div : C.MarkedDivision ρ C')
    (hp : H.bundle.picClass.ParallelogramLaw)
    (aut : R.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E))
    (pair : Pairing (CMType.conjBy (E := E) ρ).toPlaceEmbedding ρ) :
    ∃ F : AnalyticFrame (fun z => (C'.e z).left) H.bundle,
      F.Metric (realLattice (Fibre E ρ) Unit) (fockForm _) := by
  obtain ⟨F,D,χ,hF,hD⟩ := C'.exists_appell hc' hp
  refine metric_of_riemann _ F hD signed_appell (riemann_of_phases (realLattice (Fibre E ρ) Unit) ?_) hF
  intro N hN v w hv hw
  obtain ⟨a,rfl,ha⟩ := WeilComparison.rational_of_division hN hv
  obtain ⟨b,rfl,hb⟩ := WeilComparison.rational_of_division hN hw
  let x : Unit → 𝔸f E := finiteImage (E := Fibre E ρ) a
  let y : Unit → 𝔸f E := finiteImage (E := Fibre E ρ) b
  have hxa : Approximates (E := Fibre E ρ) x N a := ⟨0,zero_mem _,by simp [x]⟩
  have hyb : Approximates (E := Fibre E ρ) y N b := ⟨0,zero_mem _,by simp [y]⟩
  obtain ⟨u,hu⟩ := rational_approx (E := E) x hN
  obtain ⟨v',hv'⟩ := rational_approx (E := E) y hN
  have hx : N • x ∈ New.stdLattice E Unit := ha
  have hy : N • y ∈ New.stdLattice E Unit := hb
  have he := C.matching_points ρ C' act act' div hN hx hu hxa
  have hf := C.matching_points ρ C' act act' div hN hy hv' hyb
  have H := comm_conjugate ρ C C' R F hp hc hc' aut hF signed_appell hD
    (division_of_approx hx hu) (division_of_approx hy hv') hv hw he hf
  rw [H,phase_address hx hy hu hv',phase_address ha hb hxa hyb]
  exact map_self_dual _ ρ pair _

end Colmez.Vacuum.IntegralSection.Chart
