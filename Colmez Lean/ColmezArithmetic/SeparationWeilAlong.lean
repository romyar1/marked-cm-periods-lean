import ColmezArithmetic.SeparationWeilFinite

/-!
# The finite pairing determines the metric before taking global sections

Apply the commutator calculation to an arbitrary line on the torus
chart. No global section or basis of that line is used.
-/
noncomputable section
open New New.Variety New.Space New.Arakelov NumberField CategoryTheory AlgebraicGeometry CommRingCat
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical
namespace Colmez.Vacuum.IntegralSection.Chart
open Refinement WeilComparison
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    {J : Type} {M : LineBundle B.A.left J}

section
variable {C : H.Chart σ E} (N : ℕ)
    (F : AnalyticFrame (fun z => (C.e z).left) M)
    {D : RealComplexForm (TorusSpace E)} {χ : TorusSpace E → ℂ}

set_option maxHeartbeats 1500000 in
theorem comm_frame_along (aut : F.Multiplier (realLattice E Unit) D χ)
    (hD : IsAppellHumbert (L := realLattice E Unit) D χ) :
    ∃ G : AnalyticFrame (fun z => (tripleMap C.e z).left) (commLine M N),
      G.Transforms (triplePeriods (realLattice E Unit)) (fun _ _ => 1) ∧
      ∀ (w : Fin 3 → TorusSpace E) (i j k : J), G.value w (commIndex i j k) =
        (F.value (w 0 + N • w 1) i * F.value (N • w 0) k * F.value (w 1) j) *
        (F.value (N • w 0 + w 1) j * F.value (w 0) i * F.value (N • w 1) k)⁻¹ := by
  let x := Face.x C
  let y := Face.y C
  let ax := x.times N
  let by' := y.times N
  have m (w : C.Face) := w.along_appell F aut
  have u := ((m (x.plus by')).mul (m ax)).mul (m y)
  have v := ((m (ax.plus y)).mul (m x)).mul (m by')
  refine ⟨_,u.quotient v ?_ ?_,fun _ _ _ _ => rfl⟩
  · intro l hl w
    exact factor_nsmul N _ _ hD (hl 0) (hl 1)
  · intro l hl w
    exact mul_ne_zero (mul_ne_zero (WeilComparison.factor_ne _ hD ((ax.plus y).periods l hl))
      (WeilComparison.factor_ne _ hD (hl 0))) (WeilComparison.factor_ne _ hD (by'.periods _ hl))

end
section
variable (C : H.Chart σ E) (F : AnalyticFrame (fun z => (C.e z).left) M)
    {D : RealComplexForm (TorusSpace E)} {χ : TorusSpace E → ℂ}
    {N : ℕ} (x y : TorusSpace E)

set_option maxHeartbeats 1600000 in
theorem comm_reading_along (hc : C.Covers) (aut : F.Multiplier (realLattice E Unit) D χ)
    (hD : IsAppellHumbert (L := realLattice E Unit) D χ)
    {u : ((J × J) × J) × ((J × J) × J) → PointFn (Triple B.A).left}
    (hu : (commLine M N).IsFrame u) (hx : N • x ∈ realLattice E Unit)
    (hy : N • y ∈ realLattice E Unit) (i j k : J)
    (hi : LandsIn (C.e x).left (M.opens i)) (hj : LandsIn (C.e y).left (M.opens j))
    (hk : LandsIn (C.e 0).left (M.opens k)) :
    u (commIndex i j k) (of ℂ) (lift (C.e x) (lift (C.e y) 0)).left =
      D.riemannPhase (N • x) y * u (commIndex k k k) (of ℂ) (0 : Over.mk (complexBase σ) ⟶ Triple B.A).left := by
  obtain ⟨G,hG,hval⟩ := comm_frame_along N F aut hD
  have h₀ := hk
  rw [map_zero] at h₀
  have hh : tripleMap C.e (triple x y) = lift (C.e x) (lift (C.e y) 0) := by
    change lift (C.e x) (lift (C.e y) (C.e 0)) = _
    rw [map_zero]
  have hi' := comm_inside M (C.e x) (C.e y) i j k
    ((map_nsmul C.e N x).symm.trans ((C.kernel _).mpr hx))
    ((map_nsmul C.e N y).symm.trans ((C.kernel _).mpr hy)) hi hj h₀
  have h₀' := rosati_zero M (N : ℤ) (N : ℤ) h₀
  have h := Refinement.frame_compare (tripleMap C.e) (triple_ker _ C.kernel)
    (triple_hol C.e hc.1) _ G hu hG (triple x y) 0 (commIndex i j k) (commIndex k k k)
    (by rw [hh]; exact hi') (by rw [map_zero]; exact h₀')
  have hz : G.value 0 (commIndex k k k) = 1 := by
    have nz := F.nonzero _ _ hk
    simp only [hval,Pi.zero_apply,smul_zero,zero_add]
    exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero nz nz) nz)
  have ht : G.value (triple x y) (commIndex i j k) = (D.riemannPhase (N • x) y)⁻¹ := by
    have ha (l : TorusSpace E) (hl : l ∈ realLattice E Unit) :
        F.value l k = automorphy D χ l 0 * F.value 0 k := by
      simpa only [zero_add,automorphy] using aut l hl 0 k hk
    rw [hval]
    change F.value (x + N • y) i * F.value (N • x) k * F.value y j *
      (F.value (N • x + y) j * F.value x i * F.value (N • y) k)⁻¹ = _
    rw [add_comm (N • x) y,aut _ hy _ _ hi,aut _ hx _ _ hj,ha _ hx,ha _ hy]
    exact ratio_cancel N x y hD hx hy (F.nonzero _ _ hi) (F.nonzero _ _ hj) (F.nonzero _ _ hk)
  rw [ht,hz,one_mul,hh,map_zero] at h
  have hn : D.riemannPhase (N • x) y ≠ 0 := by rw [phase_exp N x y hD]; exact Complex.exp_ne_zero _
  rw [← h,← mul_assoc,mul_inv_cancel₀ hn,one_mul]
end

variable [ModuleObj (𝓞 E) B.A] (C : H.Chart σ E)
set_option maxHeartbeats 1950000 in
theorem metric_of_pairing_along (hc : C.Covers) (act : C.Equivariant)
    (hp : M.picClass.ParallelogramLaw) (test : FinitePairing (B := B) M C.e) :
    ∃ F : AnalyticFrame (fun z => (C.e z).left) M,
      F.Metric (realLattice E Unit) (fockForm _) := by
  obtain ⟨F,D,χ,hF,hD⟩ := C.exists_appell_along M hc hp
  refine metric_of_riemann _ F hD signed_appell (riemann_of_phases (realLattice E Unit) ?_) hF
  intro N hN v w hv hw
  obtain ⟨a,x,rfl,hx,ha,hxa⟩ := C.level_representative act hN hv
  obtain ⟨b,y,rfl,hy,hb,hyb⟩ := C.level_representative act hN hw
  obtain ⟨u,hu,h⟩ := test N hN
  obtain ⟨i,hi⟩ := M.exists_landsIn (C.e (realImage x)).left
  obtain ⟨j,hj⟩ := M.exists_landsIn (C.e (realImage y)).left
  obtain ⟨k,hk⟩ := M.exists_landsIn (C.e 0).left
  change a • generatorImage C.e hN = _ at hx
  change b • generatorImage C.e hN = _ at hy
  have he := h a b i j k (by rw [hx]; exact hi) (by rw [hy]; exact hj) hk
  rw [hx,hy,C.comm_reading_along F _ _ hc hF hD hu hv hw i j k hi hj hk] at he
  rw [phase_address ha hb hxa hyb]
  rw [map_zero] at hk
  let _ : ModuleObj ℤ B.A := New.instModuleObjInt
  have hz := rosati_zero M (N : ℤ) (N : ℤ) hk
  exact mul_right_cancel₀ (hu.2 _ _ _ hz).ne_zero he

end Colmez.Vacuum.IntegralSection.Chart
