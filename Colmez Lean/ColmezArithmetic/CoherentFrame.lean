import ColmezArithmetic.ConjHodge
import ColmezArithmetic.ConjComparison
import ColmezArithmetic.RectCoherent

/-!
# Independence of the Riemann operator from a choice of frame

At a fixed uniformization the Picard class determines the alternating
form, hence its representative for the nondegenerate Hodge pairing.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open Complex New.ThetaTori ERH.Colmez New.Arakelov
namespace Colmez.Duality
variable {ι : Type} [Fintype ι] {A : Over (Spec (of ℂ))} [AddObj A]
    (u : Uniformisation A (ι → ℂ))

set_option maxHeartbeats 1500000 in
theorem same_operator {I J : Type} {N : LineBundle A.left I} {M : LineBundle A.left J}
    (hn : N.IsLinearSystem) (hm : M.IsLinearSystem) (h : N.picClass = M.picClass)
    {B B' : RealComplexForm (ι → ℂ)} {χ χ' : (ι → ℂ) → ℂ}
    (F : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1)
    (D : AnalyticPowerFrame M (atGeneric (O := ℂ) u.expMap) 1)
    (hF : IsAppellHumbert (L := u.lattice) B χ)
    (hD : IsAppellHumbert (L := u.lattice) B' χ')
    (sF : ∀ l ∈ u.lattice, ∀ z i,
      F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    (sD : ∀ l ∈ u.lattice, ∀ z i,
      D.value (z+l) i = χ' l * exp (B' l z + B' l l / 2) * D.value z i)
    {r t : (ι → ℂ) ≃L[ℂ] (ι → ℂ)}
    (hr : ∀ a z, hodgePeriodPairing ι (r a) z = B.riemannForm a z)
    (ht : ∀ a z, hodgePeriodPairing ι (t a) z = B'.riemannForm a z) :
    r = t := by
  obtain ⟨_,⟨H⟩⟩ := F.exists_thetaCoords u.holomorphicAt hn u.atGeneric_add_of_mem hF
    (fun l hl z i _ => sF l hl z i)
  obtain ⟨_,⟨G⟩⟩ := D.exists_thetaCoords u.holomorphicAt hm u.atGeneric_add_of_mem hD
    (fun l hl z i _ => sD l hl z i)
  have hf := (H.riemannForm_eq_of_isFrame G (LineBundle.picClass_eq_iff.mp h).choose_spec
    u.holomorphicAt u.atGeneric_add_of_mem).1
  apply ContinuousLinearEquiv.ext
  funext a
  apply LinearMap.ker_eq_bot.mp (hodgePeriodPairing_nondegenerate ι).ker_eq_bot
  apply LinearMap.ext
  intro z
  rw [hr,ht,hf]

end Colmez.Duality
