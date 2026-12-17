import ColmezArithmetic.StableIdealDivision
import New.Derivatives.Vacuum.PhysicalCMDivisionGalois

/-!
# Scalar action on every finite division group

The argument applies to any CM type with full order action and an
arbitrary period ideal. No principal polarization is used.
-/
noncomputable section
open NumberField New New.Variety New.Space AlgebraicGeometry CategoryTheory Filter
open scoped Classical Topology
namespace Colmez.Stable
variable {E I : Type} [Field E] [NumberField E] [Fintype I] [Nonempty I]

set_option maxHeartbeats 1400000 in
theorem division_scalar {D : Type} [AddCommGroup D] [Module (𝓞 E) D]
    (χ : I → E →+* ℂ) {Λ : Submodule ℤ (I → ℂ)} [IsFullRankLattice Λ]
    (dim : Module.finrank ℚ E = Module.finrank ℝ (I → ℂ))
    (f : (I → ℂ) →+ D) (onto : Function.Surjective f)
    (ker : ∀ v, f v = 0 ↔ v ∈ Λ)
    (act : ∀ (a : 𝓞 E) v, f (fun i => χ i a * v i) = a • f v)
    {m : ℕ} (hm : m ≠ 0) (φ : Module.End (𝓞 E) (Submodule.torsionBy (𝓞 E) D (m : 𝓞 E))) :
    ∃ c : 𝓞 E, ∀ x, φ x = c • x := by
  have stable (a : 𝓞 E) v (hv : v ∈ Λ) : (fun i => χ i a * v i) ∈ Λ :=
    (ker _).mp ((act a v).trans (by rw [(ker v).mpr hv,smul_zero]))
  obtain ⟨w,J,_,h1,hJ⟩ := Vacuum.exists_fractionalIdeal_of_stable_periods χ Λ dim stable
  have ne : J ≠ 0 := fun h => one_ne_zero ((FractionalIdeal.mem_zero_iff _).mp (h ▸ h1))
  obtain ⟨b,hb,gen⟩ := division_generator J ne hm
  let g : E →+ (I → ℂ) :=
    { toFun := fun a i => χ i a * w i
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [add_mul] }
  have period (a : E) (ha : a ∈ J) : f (g a) = 0 :=
    (ker _).mpr ((hJ _).mpr ⟨a,ha,rfl⟩)
  have hmb : (m : 𝓞 E) • f (g b) = 0 := by
    rw [Nat.cast_smul_eq_nsmul,← map_nsmul,← map_nsmul]
    exact period _ hb
  let y : Submodule.torsionBy (𝓞 E) D (m : 𝓞 E) := ⟨f (g b),hmb⟩
  have cyc (x : Submodule.torsionBy (𝓞 E) D (m : 𝓞 E)) : ∃ c : 𝓞 E, x = c • y := by
    obtain ⟨z,hz⟩ := onto x.val
    have hzm : m • z ∈ Λ := by
      rw [← ker,map_nsmul,hz,← Nat.cast_smul_eq_nsmul (𝓞 E)]
      exact x.property
    obtain ⟨a,ha,he⟩ := (hJ _).mp hzm
    let r := a / m
    have hr : m • r = a := by
      rw [nsmul_eq_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm)]
    have hzr : z = g r := by
      apply smul_right_injective (I → ℂ) (Nat.cast_ne_zero (R := ℂ) |>.mpr hm)
      change (m : ℂ) • z = (m : ℂ) • g r
      rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,← map_nsmul,hr]
      exact he
    obtain ⟨c,hc⟩ := gen r (hr.symm ▸ ha)
    have heq := period _ hc
    rw [map_sub,map_sub,sub_eq_zero] at heq
    refine ⟨c,Subtype.ext ?_⟩
    change x.val = c • f (g b)
    rw [← hz,hzr,heq,← act]
    exact congrArg f (funext fun i => by simp [g,mul_assoc])
  obtain ⟨c,hc⟩ := cyc (φ y)
  refine ⟨c,fun x => ?_⟩
  obtain ⟨d,rfl⟩ := cyc x
  rw [map_smul,hc,smul_comm]

end Colmez.Stable
