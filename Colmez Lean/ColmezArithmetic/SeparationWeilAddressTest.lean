import ColmezArithmetic.SeparationWeilAlongSign

/-!
# The finite pairing read from a signed frame on an arbitrary line

The algebraic commutator is trivialized by the parallelogram identity.
Its normalized values on the CM multiples of the chosen generator are
computed from the analytic frame, before choosing any global section.
-/
noncomputable section
open New New.Variety New.Space New.Arakelov New.stdLattice NumberField CategoryTheory AlgebraicGeometry CommRingCat
open scoped Classical
namespace Colmez.Vacuum.WeilComparison
variable {E : Type} [Field E] [CMType E] [WeilData E] {N : ℕ}

theorem address_multiple (hN : N ≠ 0) (a : 𝓞 E) :
    N • ((a : E) • divisionAddress E N) ∈ New.stdLattice E Unit ∧
    Approximates ((a : E) • divisionAddress E N) N ((a : E) • divisionGenerator E hN) := by
  constructor
  · rw [smul_comm N (a : E),address_clear hN]
    intro i
    rw [Pi.smul_apply,Pi.one_apply,Algebra.smul_def,mul_one]
    exact algebraMap_mem_Ô.mpr a.prop
  · have h : Approximates (divisionAddress E N) N (divisionGenerator E hN) :=
      (rational_approx (divisionAddress E N) hN).choose_spec
    obtain ⟨y,hy,he⟩ := h
    refine ⟨(a : E) • y,?_,?_⟩
    · intro i
      rw [Pi.smul_apply,Algebra.smul_def]
      exact mul_mem (algebraMap_mem_Ô.mpr a.prop) (hy i)
    · rw [map_smul,he,smul_add,smul_comm (a : E) (4*N)]

end Colmez.Vacuum.WeilComparison

namespace Colmez.Vacuum.IntegralSection.Chart
open WeilComparison Refinement
variable {E L : Type} [Field E] [CMType E] [WeilData E] [Field L] [NumberField L]
    {n : ℕ} {B : HodgeChart L n} {H : IntegralSection B.A} {σ : L →+* ℂ}
    [ModuleObj (𝓞 E) B.A] {J : Type} {M : LineBundle B.A.left J}
    (C : H.Chart σ E) (F : AnalyticFrame (fun z => (C.e z).left) M)

set_option maxHeartbeats 1700000 in
theorem pairing_of_signed_along (hc : C.Covers) (act : C.Equivariant)
    (hp : M.picClass.ParallelogramLaw)
    (aut : F.Multiplier (realLattice E Unit) (fockForm _) (signedFactor E)) :
    FinitePairing (B := B) M C.e := by
  intro N hN
  obtain ⟨u,hu⟩ := LineBundle.exists_isFrame_of_picClass_eq_zero (comm_class M N hp)
  refine ⟨u,hu,?_⟩
  intro a b i j k hi hj hk
  have ha (d : 𝓞 E) : d • generatorImage C.e hN =
      C.e (realImage ((d : E) • divisionGenerator E hN)) := by
    rw [diagonal_real,act]
  obtain ⟨hax,ha'⟩ := address_multiple hN a
  obtain ⟨hby,hb'⟩ := address_multiple hN b
  rw [ha a] at hi
  rw [ha b] at hj
  rw [ha a,ha b,C.comm_reading_along F _ _ hc aut signed_appell hu
    (division_of_approx hax ha') (division_of_approx hby hb') i j k hi hj hk,
    phase_address hax hby ha' hb']

end Colmez.Vacuum.IntegralSection.Chart
