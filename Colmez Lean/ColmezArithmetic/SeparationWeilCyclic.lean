import ColmezArithmetic.SeparationWeilAddressTest

/-!
# Cyclicity of every division module of the marked torus

The same finite-idele address used to recognize the period lattice
generates the whole division group over the CM order, including the
levels at ramified places. Every order-linear endomorphism is scalar.
-/
noncomputable section
open New New.stdLattice NumberField
open scoped Classical
namespace Colmez.Vacuum.WeilComparison
variable {E : Type} [Field E] [CMType E] [WeilData E]
    {D : Type} [AddCommGroup D] [Module (𝓞 E) D]
    (f : TorusSpace E →+ D) (onto : Function.Surjective f)
    (ker : ∀ z, f z = 0 ↔ z ∈ realLattice E Unit)
    (act : ∀ (a : 𝓞 E) z, f (diagonal a z) = a • f z)
    {m : ℕ} (hm : m ≠ 0)

include onto ker act hm in
theorem division_cyclic :
    ∃ g : Submodule.torsionBy (𝓞 E) D (m : 𝓞 E),
      ∀ x : Submodule.torsionBy (𝓞 E) D (m : 𝓞 E), ∃ a : 𝓞 E, x = a • g := by
  have clear : (m : 𝓞 E) • f (realImage (divisionGenerator E hm)) = 0 := by
    rw [Nat.cast_smul_eq_nsmul,← map_nsmul,ker]
    obtain ⟨hd,he⟩ := address_multiple (E := E) hm 1
    simpa only [show ((1 : 𝓞 E) : E) = 1 from rfl,one_smul] using division_of_approx hd he
  refine ⟨⟨_,clear⟩,fun x => ?_⟩
  obtain ⟨z,hz⟩ := onto x.val
  have hx : (m : 𝓞 E) • x.val = 0 := x.property
  have hmz : m • z ∈ realLattice E Unit := by
    rw [← ker,map_nsmul,hz,← Nat.cast_smul_eq_nsmul (𝓞 E)]
    exact hx
  obtain ⟨u,rfl,hu⟩ := rational_of_division hm hmz
  obtain ⟨a,y,hy,he⟩ := address_scalar hm hu
  have hg : Approximates (divisionAddress E m) m (divisionGenerator E hm) :=
    (rational_approx (divisionAddress E m) hm).choose_spec
  have hu' : Approximates (finiteImage u) m u := ⟨0,zero_mem _,by simp⟩
  obtain ⟨y',hy',he'⟩ := address_approx a hy he hu' hg
  let v := (a : E) • divisionGenerator E hm
  have hdiff : realImage u - realImage v ∈ realLattice E Unit := by
    refine mem_realLattice.mpr ⟨u - v,?_,map_sub realImageHom _ _⟩
    rw [mem_idealLattice,map_sub,he',add_sub_cancel_left]
    exact nsmul_mem hy' _
  refine ⟨a,Subtype.ext ?_⟩
  have h := (ker _).mpr hdiff
  rw [map_sub,hz,sub_eq_zero] at h
  exact h.trans ((congrArg f (diagonal_real a _)).trans (act a _))

include onto ker act hm in
theorem division_scalar (φ : Module.End (𝓞 E) (Submodule.torsionBy (𝓞 E) D (m : 𝓞 E))) :
    ∃ a : 𝓞 E, ∀ x, φ x = a • x := by
  obtain ⟨g,hg⟩ := division_cyclic f onto ker act hm
  obtain ⟨a,ha⟩ := hg (φ g)
  refine ⟨a,fun x => ?_⟩
  obtain ⟨b,rfl⟩ := hg x
  rw [map_smul,ha,smul_comm]

end Colmez.Vacuum.WeilComparison
