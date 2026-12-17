import ColmezArithmetic.CoherentRecovery
import ColmezArithmetic.ExtensionBaseDimension
import ColmezArithmetic.GraphPolarizedPair

/-! # A simultaneous choice of the two marked exponentials over all lifts -/
noncomputable section
open New New.Arakelov New.Variety New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat
open SharedLean.CM ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.CMExponential
open Colmez.Graph Vacuum.Refinement
variable {n : ℕ} {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {σ₀ σ : L →+* ℂ} {e : Fin n → E →ₐ[ℚ] L}
    {Λ Γ : Submodule ℤ (Fin n → ℂ)}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj (𝓞 E) A] [ModuleObj (𝓞 E) B]
    (U : CMExponential A e σ₀ Λ)
    (V : CMExponential B e σ₀ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Λ))
    {J : Type} {N : LineBundle (fibre σ₀ A).left J}
    (X : CMExponential A e σ Γ)
    (Y : CMExponential B e σ ((ERH.Colmez.hodgePeriodPairing _).dualSubmodule Γ))

open Colmez.Duality
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000

theorem PolarizingLine.reads (h : U.PolarizingLine V N) :
    ∃ (c : Pic (generic A).left) (g : A ⟶ B),
      N.picClass = c.pull (genericProjection σ₀ A).left ∧ Reads c g U.uniform V.uniform := by
  obtain ⟨hn,_,⟨c,hc⟩,H,χ,D,r,hD,hs,hr,g,_,hg⟩ := h
  refine ⟨c,g,hc,J,N,hn.isLinearSystem,hc,H,χ,D,r,hD,hs,hr,?_⟩
  intro z
  exact (U.rectangular_lift_fibre V (f := r.toContinuousLinearMap) (g := g)
    (fun a => (hg a).symm) z).symm

theorem all_lifts_self [Finite J] (h : U.PolarizingLine V N) : U.AllLifts V U V N := by
  obtain ⟨c,g,hc,hv⟩ := h.reads U V
  intro s hs
  exact hv.recover h.1 h.2.1 hc rfl V.dimension hv hs

theorem all_lifts_of_lift [Finite J] (h : U.PolarizingLine V N) {s : ℂ ≃+* ℂ}
    (hs : ∀ z, s (σ₀ z) = σ z) (hl : U.IsLift V X Y N s) : U.AllLifts V X Y N := by
  obtain ⟨c,g,hc,hv⟩ := h.reads U V
  have hy := hv.of_lifted (x := X.uniform) (y := Y.uniform) h.1 hc hs hl
  intro t ht
  exact hv.recover h.1 h.2.1 hc rfl V.dimension hy ht

theorem conjugate_pair_all [IsCMField E] (hi : Function.Injective e) (h : U.PolarizedOver V) :
    U.Simultaneous V := by
  obtain ⟨I,hI,M,hm⟩ := h.line U V
  refine ⟨I,hI,M,hm,U.all_lifts_self V hm,?_⟩
  intro τ _
  obtain ⟨s,hs⟩ := New.exists_ringEquiv_extend rfl σ₀ τ σ₀.injective τ.injective
  obtain ⟨Δ,U',V',hl⟩ := U.conjugate_pair_with_data V hi U.dimension V.dimension hm.1 hm.2.1
    (projective_complex _) τ s hs
  exact ⟨Δ,U',V',U.all_lifts_of_lift V U' V' hm hs hl⟩

theorem simultaneous_transport : SimultaneousTransport := by
  intro n E L _ _ _ _ _ σ e Λ A B _ _ _ _ U V hi h
  exact U.conjugate_pair_all V hi h

end Colmez.CMExponential
