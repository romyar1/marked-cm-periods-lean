import New.Derivatives.Vacuum.HodgeDualEveryEmbedding
import New.Derivatives.Vacuum.HodgeSelfDualRealLattice
import New.Derivatives.Vacuum.CommutatorKernelConjugate
import New.Derivatives.Vacuum.PullSectionIso

/-!
# Conjugating the scalar of the Hodge polarization
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open ERH.Colmez New.Arakelov
open scoped MonoidalCategory

set_option maxHeartbeats 1200000

variable {ι : Type} [Fintype ι]
    {A X : Over (Spec (of ℂ))} [AddObj A] [AddObj X]
    {J : Type} {N : LineBundle A.left J} {ρ : ℂ ≃+* ℂ}
    {f : (Over.map (specMap ρ.toRingHom)).obj X ⟶ A}
    {u : Uniformisation A (ι → ℂ)} {v w : Uniformisation X (ι → ℂ)}
    (D : ConjDualData ρ N f f u u v w)

/-- With these sign conventions, a positive power of the Fock polarization
is represented by negative multiplication through the Hodge pairing. -/
theorem native_rep {d : ℕ} (form : ∀ x y,
    D.form.riemannForm x y = d • (fockForm ι).riemannForm x y) (x : ι → ℂ) :
    D.rep x = -(d • x) := by
  apply LinearMap.ker_eq_bot.mp (hodgePeriodPairing_nondegenerate ι).ker_eq_bot
  apply LinearMap.ext
  intro y
  rw [D.rep_pairing,form,map_neg,map_nsmul]
  simp only [LinearMap.neg_apply,LinearMap.smul_apply,hodgePeriodPairing_eq_neg_riemannForm,
    smul_neg,neg_neg]

/-- A scalar polarization remains scalar on every conjugate scheme. The proof
checks it on sections by pulling back the points of the source. -/
theorem conjugate_multiple [ModuleObj ℤ A] [ModuleObj ℤ X]
    (h : IsGroupBaseChange (R := ℤ) (specMap ρ.toRingHom) f)
    {d : ℕ} (form : ∀ x y, D.form.riemannForm x y = d • (fockForm ι).riemannForm x y)
    (x : ι → ℂ) :
    w.expMap (D.repD x) = -(d • v.expMap x) := by
  have : IsIso (specMap ρ.toRingHom) := isIso_specMap_ringEquiv ρ
  rw [← D.lamD_lift]
  obtain ⟨z,hz⟩ := h.pullSection_surjective (v.expMap x)
  obtain ⟨a,rfl⟩ := u.surjective z
  rw [← hz,← pullSection_comp_hom h h D.lam D.lamD D.lamD_square,
    D.lam_lift,native_rep D form,map_neg,map_nsmul,map_neg,map_nsmul]

omit [AddObj X] in
/-- The two arrows to the marked initial fibre in a conjugate pair coincide
whenever both cover the same comparison of integral projections. -/
theorem unique_projection {S : Scheme.{0}} {Y : Over S} [AddObj Y]
    {R : Type} [Ring R] [ModuleObj R A] [ModuleObj R Y]
    {b : Spec (of ℂ) ⟶ S} {p : (Over.map b).obj A ⟶ Y}
    (hp : IsGroupBaseChange (R := R) b p)
    {g : (Over.map (specMap ρ.toRingHom)).obj X ⟶ A}
    (eq : f.left ≫ p.left = g.left ≫ p.left) : f = g := by
  apply Over.OverMorphism.ext
  exact hp.isPullback.hom_ext eq ((Over.w f).trans (Over.w g).symm)

end Colmez.Vacuum.IdealPeriods
