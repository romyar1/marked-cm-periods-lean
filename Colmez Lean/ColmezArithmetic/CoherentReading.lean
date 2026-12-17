import ColmezArithmetic.CoherentFrame
import ColmezArithmetic.CoherentLifts
import ColmezArithmetic.GraphRectangularLift

/-! # The class and polarization map determine the second uniformization -/
noncomputable section
open New New.Arakelov New.Variety New.Space NumberField CategoryTheory AlgebraicGeometry CommRingCat
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
namespace Colmez.Duality
open Colmez.Graph Vacuum.Refinement
variable {n : ℕ} {L : Type} [Field L] [NumberField L]
    {σ₀ σ : L →+* ℂ}
    {A B : Over (Spec (of (𝓞 L)))} [IsAbelianScheme A] [IsAbelianScheme B]
    {c : Pic (generic A).left} {g : A ⟶ B}
    {u : Uniformisation (fibre σ₀ A) (Fin n → ℂ)}
    {v : Uniformisation (fibre σ₀ B) (Fin n → ℂ)}
    {x : Uniformisation (fibre σ A) (Fin n → ℂ)}
    {y w : Uniformisation (fibre σ B) (Fin n → ℂ)}
    {J : Type} {N : LineBundle (fibre σ₀ A).left J}
    {s : ℂ ≃+* ℂ}
    {f : (Over.map (specMap s.toRingHom)).obj (fibre σ A) ⟶ fibre σ₀ A}
    {k : (Over.map (specMap s.toRingHom)).obj (fibre σ B) ⟶ fibre σ₀ B}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 230000

def Reads (C : Pic (generic A).left) (h : A ⟶ B)
    (a : Uniformisation (fibre σ A) (Fin n → ℂ))
    (b : Uniformisation (fibre σ B) (Fin n → ℂ)) : Prop :=
  ∃ (I : Type) (M : LineBundle (fibre σ A).left I), M.IsLinearSystem ∧
    M.picClass = C.pull (genericProjection σ A).left ∧
    ∃ (H : RealComplexForm (Fin n → ℂ)) (χ : (Fin n → ℂ) → ℂ)
      (D : AnalyticPowerFrame M (atGeneric (O := ℂ) a.expMap) 1)
      (r : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)),
      IsAppellHumbert (L := a.lattice) H χ ∧
      (∀ l ∈ a.lattice, ∀ z i,
        D.value (z + l) i = χ l * Complex.exp (H l z + H l l / 2) * D.value z i) ∧
      (∀ z t, ERH.Colmez.hodgePeriodPairing _ (r z) t = H.riemannForm z t) ∧
      ∀ z, a.expMap z ≫ fibreHom σ h = b.expMap (r z)

theorem Reads.unique (hy : Reads c g x y) (hw : Reads c g x w) : y = w := by
  obtain ⟨_,_,hn,hc,_,_,F,r,hF,sF,hr,ey⟩ := hy
  obtain ⟨_,_,hm,hd,_,_,D,t,hD,sD,ht,ew⟩ := hw
  obtain rfl := same_operator x hn hm (hc.trans hd.symm) F D hF hD sF sD hr ht
  have he : y.expMap = w.expMap := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨a,rfl⟩ := r.surjective z
    exact (ey a).symm.trans (ew a)
  have hl : y.lattice = w.lattice := by
    ext z
    rw [y.eq_zero_iff,w.eq_zero_iff,he]
  cases y
  cases w
  cases he
  cases hl
  rfl

theorem Reads.original (hu : Reads c g u v) (hn : N.IsLinearSystem)
    (hc : N.picClass = c.pull (genericProjection σ₀ A).left)
    (D : ConjDualData s N f k u v x w) (z : Fin n → ℂ) :
    u.expMap z ≫ D.lam = u.expMap z ≫ fibreHom σ₀ g := by
  obtain ⟨_,_,hm,hd,_,_,F,_,hF,sF,hr,ev⟩ := hu
  rw [D.lam_lift,same_operator u hn hm (hc.trans hd.symm) D.frame F D.data hF D.shift sF
    D.rep_pairing hr,ev]

end Colmez.Duality
