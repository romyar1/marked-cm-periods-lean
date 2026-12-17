import ColmezArithmetic.ConjSigned
import ColmezArithmetic.ConjArithmetic
import ColmezArithmetic.ConjPolarizer
import ColmezArithmetic.ConjForm
import ColmezArithmetic.ConjGauge
import ColmezArithmetic.SeparationSignTate

/-!
# Existence of signed geometric charts on conjugate CM fibres
-/

noncomputable section
namespace Colmez.Vacuum.IdealPeriods

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Variety New.Space
open ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel
open scoped Classical
open New.ThetaTori Colmez.Vacuum.Refinement

set_option synthInstance.maxHeartbeats 330000
set_option maxHeartbeats 2300000

variable {K E : Type} [Field K] [Field E] [CMType E]
    {M : CubicalFibreModel (Spec (of (𝓞 K)))} [act : ModuleObj (𝓞 E) M.group]
    {η : K →+* ℂ} {ρ : ℂ ≃+* ℂ}
variable [W : WeilData E] {ι : K →+* ℂ}
    {J : Type} [Finite J] {N : LineBundle ((Over.pullback (complexBase ι)).obj M.group).left J}
    {d : ℕ}

theorem calibrated_axes (T : IdealPeriods M E η ρ)
    (cert : UnitCertificate E) (par : M.line.picClass.ParallelogramLaw)
    (graph : (ratio M.line (characteristic E)).picClass = 0)
    (hη : ρ.toRingHom.comp ι = η) {C : GeometricFibreChart ι M E} (cal : T.Calibrated C)
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase ι)).obj M.group).hom)
    (cls : N.picClass =
      d • (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left).picClass) :
    ∃ (V : WeilData (Fibre E ρ)) (c : Eˣ), letI := V
      SignedAxes M η (Fibre E ρ)
        (markedExpMap (M := M) (T.uniformisation.ofLinearEquiv (T.fockCoordinates c))) := by
  obtain ⟨j,B,χ,F,hj,pos,data,shift,trace⟩ := T.exists_positive par hη cal emb cls
  obtain ⟨c,V,hc,hj',ht⟩ := T.weil_transport j hj pos cert
  let := V
  refine ⟨V,c,?_⟩
  let p := T.fockCoordinates c
  let u := T.uniformisation.ofLinearEquiv p
  have lat : u.lattice = realLattice (Fibre E ρ) Unit :=
    T.fockLattice c (T.matches_of_idele c hc)
  have hp (l) (hl : l ∈ realLattice (Fibre E ρ) Unit) : p l ∈ T.uniformisation.lattice :=
    show l ∈ u.lattice from lat.symm ▸ hl
  have form := T.fock_form c hj' trace
  obtain ⟨ξ,D,ah,aut⟩ := gauge_pull (E := Fibre E ρ) F data shift p hp
    (fun x y => LinearMap.congr_fun (LinearMap.congr_fun form x) y)
  let a : 𝓞 (Fibre E ρ) := characteristic E
  have ha : star a = 1 - a := eq_sub_of_add_eq (add_comm _ _ |>.trans (characteristic_trace E))
  have hmod : (2 : 𝓞 (Fibre E ρ)) ∣ traceOneStarInt (Fibre E ρ) - (1-a) := by
    rw [← ha]
    exact ht
  have cm := T.fockCM c a
  let : ModuleObj (𝓞 (Fibre E ρ)) M.group := act
  exact signed_axes (M := M) u lat a ha hmod graph cm D ah aut

/-- Signed conjugate charts with no input prescribing a target lattice or
torsion labels, and with all changes of tangent coordinates diagonal. -/
theorem exists_signed_axes
    (cert : UnitCertificate E) (par : M.line.picClass.ParallelogramLaw)
    (graph : (ratio M.line (characteristic E)).picClass = 0)
    (hη : ρ.toRingHom.comp ι = η) (C : GeometricFibreChart ι M E) (hC : C.IsCMMarked)
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase ι)).obj M.group).hom)
    (cls : N.picClass =
      d • (M.line.pull ((Over.mapPullbackAdj (complexBase ι)).counit.app M.group).left).picClass)
    (u : Uniformisation ((Over.pullback (complexBase η)).obj M.group) (InfinitePlace E → ℂ))
    (cm : ∀ (a : 𝓞 E) x, markedExpMap (M := M) u
      (fun i => ρ (Φ i (a : E)) * x i) = a • markedExpMap u x) :
    ∃ (V : WeilData (Fibre E ρ)) (q : InfinitePlace E → ℂ)
      (p : (InfinitePlace (Fibre E ρ) × Unit → ℂ) ≃L[ℂ] (InfinitePlace E → ℂ)),
      (∀ i, q i ≠ 0) ∧ (∀ z i, p z i = q i * z (places E ρ i,())) ∧
      (letI := V
       SignedAxes M η (Fibre E ρ) (markedExpMap (M := M) (u.ofLinearEquiv p))) := by
  subst η
  obtain ⟨T,hT,cal⟩ := exists_calibrated C hC u cm
  obtain ⟨V,c,H⟩ := T.calibrated_axes cert par graph rfl cal emb cls
  let := V
  refine ⟨V,T.multiplier c,T.fockCoordinates c,?_,T.fockCoordinates_apply c,?_⟩
  · intro i
    exact mul_ne_zero (mul_ne_zero (T.vector_ne i) ((map_ne_zero _).mpr
      ((map_ne_zero _).mpr c.ne_zero))) (scaleIdele_fst_ne_zero _)
  · rw [← hT]
    exact H

end Colmez.Vacuum.IdealPeriods
