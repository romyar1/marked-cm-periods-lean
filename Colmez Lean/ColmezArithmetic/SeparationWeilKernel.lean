import ColmezArithmetic.SeparationWeilGenerate
import ColmezArithmetic.SeparationWeilIndex

/-!
# Recover the period kernel by testing the marked generators

Testing all integral CM multiples first shows that the ideal lattice
is contained in the kernel. Its full rank makes any extra kernel
element a division point. The same test detects that point.
-/
noncomputable section
open New New.stdLattice NumberField
open scoped Classical
namespace Colmez.Vacuum.WeilComparison
variable {E : Type} [Field E] [CMType E] [WeilData E] {D : Type} [AddCommGroup D]
    (f : TorusSpace E →+ D)

def TestsGenerators : Prop :=
  ∀ (N : ℕ) (hN : N ≠ 0) (a : 𝓞 E),
    f (realImage ((a : E) • divisionGenerator E hN)) = 0 ↔
      (a : E) • divisionAddress E N ∈ stdLattice E Unit

theorem real_generated {N : ℕ} (hN : N ≠ 0) (a : 𝓞 E) :
    realImage ((a : E) • divisionGenerator E hN) ∈ realLattice E Unit ↔
      (a : E) • divisionAddress E N ∈ stdLattice E Unit := by
  have h : Approximates (divisionAddress E N) N (divisionGenerator E hN) :=
    (rational_approx (divisionAddress E N) hN).choose_spec
  obtain ⟨y,hy,he⟩ := h
  have hm : (a : E) • ((4*N) • y) ∈ stdLattice E Unit := by
    intro i
    rw [Pi.smul_apply,Algebra.smul_def]
    exact mul_mem (algebraMap_mem_Ô.mpr a.prop) (nsmul_mem hy (4*N) i)
  rw [mem_realLattice]
  constructor
  · rintro ⟨z,hz,hze⟩
    have heq := injective_realImageHom hze
    rw [heq,mem_idealLattice,map_smul,he,smul_add] at hz
    exact (add_mem_cancel_right hm).mp hz
  · intro hs
    refine ⟨_,?_,rfl⟩
    rw [mem_idealLattice,map_smul,he,smul_add]
    exact add_mem hs hm

theorem TestsGenerators.clears {f : TorusSpace E →+ D} (test : TestsGenerators f)
    {N : ℕ} (hN : N ≠ 0) (a : 𝓞 E) :
    f (realImage ((a : E) • (N • divisionGenerator E hN))) = 0 := by
  have h := test N hN (a * N)
  rw [show ((a * N : 𝓞 E) : E) = (a : E) * N by simp,mul_smul,mul_smul,
    Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,address_clear hN] at h
  refine h.mpr fun i => ?_
  rw [Pi.smul_apply,Pi.one_apply,Algebra.smul_def,mul_one]
  exact algebraMap_mem_Ô.mpr a.prop

theorem TestsGenerators.inclusion {f : TorusSpace E →+ D} (test : TestsGenerators f)
    {z : TorusSpace E} (hz : z ∈ realLattice E Unit) : f z = 0 := by
  obtain ⟨u,hu,rfl⟩ := mem_realLattice.mp hz
  obtain ⟨N,hN,a,b,he⟩ := generate u hu
  have h := test.clears one_ne_zero b
  rw [one_smul] at h
  rw [he,realImage_add,map_add,test.clears hN a,h,zero_add]

theorem TestsGenerators.exact {f : TorusSpace E →+ D} (test : TestsGenerators f)
    {z : TorusSpace E} (hz : f z = 0) {N : ℕ} (hN : N ≠ 0)
    (hm : N • z ∈ realLattice E Unit) : z ∈ realLattice E Unit := by
  obtain ⟨u,rfl,hu⟩ := rational_of_division hN hm
  obtain ⟨a,y,hy,he⟩ := address_scalar hN hu
  have hg : Approximates (divisionAddress E N) N (divisionGenerator E hN) :=
    (rational_approx (divisionAddress E N) hN).choose_spec
  have hu' : Approximates (finiteImage u) N u := ⟨0,zero_mem _,by simp⟩
  obtain ⟨y',hy',he'⟩ := address_approx a hy he hu' hg
  let v := (a : E) • divisionGenerator E hN
  have hdiff : realImage u - realImage v ∈ realLattice E Unit := by
    refine mem_realLattice.mpr ⟨u - v,?_,map_sub realImageHom _ _⟩
    rw [mem_idealLattice,map_sub,he',add_sub_cancel_left]
    exact nsmul_mem hy' _
  have h := test.inclusion hdiff
  rw [map_sub,hz,zero_sub,neg_eq_zero] at h
  have hv := (real_generated hN a).mpr ((test N hN a).mp h)
  simpa only [v,sub_add_cancel] using add_mem hdiff hv

theorem TestsGenerators.ker {f : TorusSpace E →+ D} (test : TestsGenerators f)
    {V : Type} [FinComplexSpace V] {Λ : Submodule ℤ V} [IsFullRankLattice Λ]
    (p : TorusSpace E ≃L[ℂ] V) (h : ∀ z, f z = 0 ↔ p z ∈ Λ) (z : TorusSpace E) :
    p z ∈ Λ ↔ z ∈ realLattice E Unit := by
  have hle : ∀ z ∈ realLattice E Unit, p z ∈ Λ := fun z hz => (h z).mp (test.inclusion hz)
  refine ⟨fun hz => ?_,hle z⟩
  obtain ⟨N,hN,hm⟩ := multiple_linear p hle hz
  exact test.exact ((h z).mpr hz) hN hm

end Colmez.Vacuum.WeilComparison
