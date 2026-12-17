import ColmezArithmetic.SeparationWeilMetric

/-!
# The algebraic pairing test at the original embedding

The test concerns the actual commutator line on the integral scheme,
evaluated at integral CM multiples of one generator. No analytic frame
or Hermitian form occurs in the test. The comparison at all rational
division pairs follows by strong approximation in the finite coordinates.
-/
noncomputable section
open New New.Variety New.Space New.Arakelov New.stdLattice NumberField CategoryTheory
open AlgebraicGeometry CommRingCat Matrix
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Classical Matrix
namespace Colmez.Vacuum.IntegralSection.Chart
open WeilComparison Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] (C : H.Chart σ E) {N : ℕ}

def levelPoint (hN : N ≠ 0) (a : 𝓞 E) :=
  a • C.e (realImage (divisionGenerator E hN))

def MarkedPairing : Prop :=
  ∀ N : ℕ, ∀ hN : N ≠ 0, ∃ u, (commLine H.bundle N).IsFrame u ∧
    ∀ a b : 𝓞 E, ∀ i j k : H.I,
      LandsIn (C.levelPoint hN a).left (H.bundle.opens i) →
      LandsIn (C.levelPoint hN b).left (H.bundle.opens j) →
      LandsIn (C.e 0).left (H.bundle.opens k) →
      u (commIndex i j k) (of ℂ) (lift (C.levelPoint hN a) (lift (C.levelPoint hN b) 0)).left =
        selfDualAddChar E (star ((b : E) • divisionAddress E N) ⬝ᵥ
          (N • ((a : E) • divisionAddress E N))) *
        u (commIndex k k k) (of ℂ) (0 : Over.mk (complexBase σ) ⟶ Triple B.A).left

theorem level_representative (act : C.Equivariant) (hN : N ≠ 0) {v : TorusSpace E}
    (hv : N • v ∈ realLattice E Unit) :
    ∃ (a : 𝓞 E) (w : Unit → E), realImage w = v ∧ C.levelPoint hN a = C.e v ∧
      N • ((a : E) • divisionAddress E N) ∈ New.stdLattice E Unit ∧
      Approximates ((a : E) • divisionAddress E N) N w := by
  obtain ⟨w,rfl,hw⟩ := WeilComparison.rational_of_division hN hv
  obtain ⟨a,y,hy,he⟩ := address_scalar hN hw
  have hg : Approximates (divisionAddress E N) N (divisionGenerator E hN) :=
    (rational_approx (divisionAddress E N) hN).choose_spec
  have hw' : Approximates (finiteImage w) N w := ⟨0,zero_mem _,by simp⟩
  have hf := C.multiple_at_half act hN a (address_approx a hy he hw' hg)
  refine ⟨a,w,rfl,?_,?_,⟨y,hy,he⟩⟩
  · rw [levelPoint,C.real_of_half hN,C.real_of_half hN,hf,smul_neg,smul_comm (4*N) a]
  · rw [smul_comm N (a : E),address_clear hN]
    intro i
    rw [Pi.smul_apply,Pi.one_apply,Algebra.smul_def,mul_one]
    exact algebraMap_mem_Ô.mpr a.prop

set_option maxHeartbeats 1950000 in
theorem metric_of_pairing (hc : C.Covers) (act : C.Equivariant)
    (hp : H.bundle.picClass.ParallelogramLaw) (test : C.MarkedPairing) :
    ∃ F : AnalyticFrame (fun z => (C.e z).left) H.bundle,
      F.Metric (realLattice E Unit) (fockForm _) := by
  obtain ⟨F,D,χ,hF,hD⟩ := C.exists_appell hc hp
  refine metric_of_riemann _ F hD signed_appell (riemann_of_phases (realLattice E Unit) ?_) hF
  intro N hN v w hv hw
  obtain ⟨a,x,rfl,hx,ha,hxa⟩ := C.level_representative act hN hv
  obtain ⟨b,y,rfl,hy,hb,hyb⟩ := C.level_representative act hN hw
  obtain ⟨u,hu,h⟩ := test N hN
  let i := C.index (realImage x)
  let j := C.index (realImage y)
  let k := C.index 0
  have hk := C.inside 0
  have he := h a b i j k (by rw [hx]; exact C.inside _) (by rw [hy]; exact C.inside _) hk
  rw [hx,hy,C.comm_reading F _ _ hc hF hD hu hv hw i j k (C.inside _) (C.inside _) hk] at he
  rw [phase_address ha hb hxa hyb]
  rw [map_zero] at hk
  let _ : ModuleObj ℤ B.A := New.instModuleObjInt
  have hz := rosati_zero H.bundle (N : ℤ) (N : ℤ) hk
  exact mul_right_cancel₀ (hu.2 _ _ _ hz).ne_zero he

end Colmez.Vacuum.IntegralSection.Chart
