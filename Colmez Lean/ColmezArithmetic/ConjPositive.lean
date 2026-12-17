/-
Adapted from Axiom Math, New/Derivatives/Vacuum/
MarkedConjugatePolarizer.lean, lines 14–60 and 85–116,
at c578e9b1b80b7d649bde82eb8f0ff02d176ae301, Apache-2.0.
See third_party/erh-totally-real/{LICENSE,NOTICE,ATTRIBUTION.md}.
-/
import New.Derivatives.Vacuum.ReferenceFrameCoordinates
import New.Derivatives.Vacuum.FibreWeilPairing
import New.Derivatives.Vacuum.AlgebraicThetaPowers
import Lib.Shimura.Uniformisation.AppellHumbert
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Adelic.Adeles.StrongApproximation

/-!
# Positivity on the conjugate period axes
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open Complex
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1000000

theorem exists_thetaCoords_power {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V}
    {Y : Scheme.{0}} {t : V → (Spec (of ℂ) ⟶ Y)} {I J : Type} {L : LineBundle Y I} {N : LineBundle Y J}
    {B : RealComplexForm V} {χ : V → ℂ}
    (F : AnalyticPowerFrame L t 1) (ht : ∀ z, HolomorphicAt t z) (gen : N.IsLinearSystem)
    (hp : ∀ l ∈ Λ, ∀ z, t (z+l) = t z) (data : IsAppellHumbert (L := Λ) B χ)
    (shift : ∀ l ∈ Λ, ∀ z i, LandsIn (t z) (L.opens i) →
      F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i)
    {d : ℕ} (cls : N.picClass = d • L.picClass) :
    ∃ θ, Nonempty (HasThetaCoords Λ t N (d • B) (χ^d) θ) := by
  obtain ⟨D, w, _, hD⟩ := (F.pow d (by simp)).exists_transport
    (show d • L.picClass = 1 • N.picClass by simpa using cls.symm) ht
  have dshift (l) (hl : l ∈ Λ) (z) (i) (hi : LandsIn (t z) (N.opens i)) :
      D.value (z+l) i = (χ^d) l * exp ((d • B) l z + (d • B) l l / 2) * D.value z i := by
    obtain ⟨j, hj⟩ := L.exists_landsIn (t z)
    have eqn (v) (hj' : LandsIn (t v) (L.opens j)) (hi' : LandsIn (t v) (N.opens i)) :
        D.value v i = F.value v j ^ d * w (fun _ ↦ j, fun _ ↦ i) _ (t v) := hD v j i hj' hi'
    rw [eqn (z+l) ((hp l hl z).symm ▸ hj) ((hp l hl z).symm ▸ hi), hp l hl z, shift l hl z j hj, eqn z hj hi]
    simp only [mul_pow, Pi.pow_apply, ← exp_nat_mul, _root_.smul_apply, nsmul_eq_mul]
    rw [show (d : ℂ) * (B l z + B l l / 2) = d * B l z + d * B l l / 2 by ring]
    ring
  exact D.exists_thetaCoords ht gen hp (data.nsmul d) dshift

/-- An ample power of the physical line makes the alternating form of every
Appell–Humbert presentation positive. -/
theorem positive_of_projective_power {A : Over (Spec (of ℂ))} [AddObj A]
    {I J V : Type} [Finite J] [FinComplexSpace V] (u : Uniformisation A V)
    {L : LineBundle A.left I} {N : LineBundle A.left J} {d : ℕ}
    (cls : N.picClass = d • L.picClass) (projective : N.IsProjEmbedding A.hom)
    (par : L.picClass.ParallelogramLaw)
    {B : RealComplexForm V} {χ : V → ℂ} (F : AnalyticPowerFrame L (atGeneric (O := ℂ) u.expMap) 1)
    (data : IsAppellHumbert (L := u.lattice) B χ)
    (shift : ∀ l ∈ u.lattice, ∀ z i, F.value (z+l) i = χ l * exp (B l z + B l l / 2) * F.value z i) :
    IsPosRiemann B := by
  have parN : N.picClass.ParallelogramLaw := by
    intro T x y
    rw [cls]
    simpa only [Pic.atPoint,map_nsmul,nsmul_add,smul_comm (2 : ℕ) d] using congrArg (d • ·) (par x y)
  obtain ⟨B',χ',θ',H',pos⟩ := u.appell_humbert projective parN
  obtain ⟨θ,⟨H⟩⟩ := exists_thetaCoords_power F u.holomorphicAt projective.isLinearSystem
    u.atGeneric_add_of_mem data (fun l hl z i _ ↦ shift l hl z i) cls
  have forms := (H.riemannForm_eq_of_isFrame H' (LineBundle.IsIsomorphic.refl N).choose_spec
    u.holomorphicAt u.atGeneric_add_of_mem).1
  refine ⟨fun v hv ↦ ?_⟩
  have positive := pos.riemannForm_pos v hv
  rw [← forms,map_nsmul] at positive
  simp only [LinearMap.smul_apply,nsmul_eq_mul] at positive
  exact pos_of_mul_pos_right positive (by positivity)

/-- Positivity on the individual complex axes detects the signs of the
global trace polarizer at all embeddings of the given CM type. -/
theorem im_pos_of_positive_trace {E V : Type} [Field E] [CMType E] [FinComplexSpace V]
    (p : (InfinitePlace E → ℂ) →L[ℂ] V) (ne : ∀ i, p (Pi.single i 1) ≠ 0)
    {B : RealComplexForm V} (pos : IsPosRiemann B) (j : E)
    (trace : ∀ a b : E, B.riemannForm (p (fun i ↦ Φ i a)) (p (fun i ↦ Φ i b)) =
      (Algebra.trace ℚ E (j * star b * a) : ℝ)) : ∀ i, 0 < (Φ i j).im := by
  classical
  let R (x y : InfinitePlace E → ℂ) := ∑ i, 2 * (Φ i j * star (y i) * x i).re
  have eqn (x y : InfinitePlace E → ℂ) : B.riemannForm (p x) (p y) = R x y := by
    let emb : E →+* (InfinitePlace E → ℂ) := RingHom.pi Φ
    have h (a : E) : ∀ v, B.riemannForm (p (emb a)) (p v) = R (emb a) v := by
      apply (denseRange_Φ (E := E)).eq
      · intro b
        change B.riemannForm (p (fun i ↦ Φ i a)) (p (fun i ↦ Φ i b)) =
          ∑ i, 2 * (Φ i j * star (Φ i b) * Φ i a).re
        simpa only [trace_eq_sum_Φ,map_mul,map_star_complex] using trace a b
    exact (denseRange_Φ (E := E)).eq (f := fun z ↦ B.riemannForm (p z) (p y)) (g := fun z ↦ R z y)
      (fun a ↦ h a y) ((B.riemannForm.flip (p y)).continuous_of_finiteDimensional.comp p.continuous)
      (by dsimp [R]; fun_prop) x
  intro i
  have h := pos.riemannForm_pos _ (ne i)
  rw [← map_smul,eqn] at h
  have val : R (Pi.single i 1) (Complex.I • Pi.single i 1) = 2 * (Φ i j).im := by
    unfold R
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  rw [val] at h
  linarith

end Colmez.Vacuum.IdealPeriods
