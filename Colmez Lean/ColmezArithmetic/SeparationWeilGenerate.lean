import ColmezArithmetic.SeparationWeilAddress

/-!
# The cleared division generators generate the period lattice

One nonzero lattice vector absorbs a multiple of the whole lattice.
A generator at that multiple supplies the missing residue classes.
This argument does not assume that the CM ideal is principal.
-/
noncomputable section
open New New.stdLattice NumberField
open scoped Classical
namespace Colmez.Vacuum.WeilComparison
variable {E : Type} [Field E] [CMType E] [W : WeilData E]

private theorem generator_ne : divisionGenerator E one_ne_zero () ≠ 0 := by
  intro hz
  have hg : Approximates (divisionAddress E 1) 1 (divisionGenerator E one_ne_zero) :=
    (rational_approx (divisionAddress E 1) one_ne_zero).choose_spec
  obtain ⟨y,hy,he⟩ := hg
  have h' : (0 : 𝔸f E) = 1 + 4 * y () := by
    have h := congrFun he ()
    change W.α⁻¹.val * algebraMap E (𝔸f E) (divisionGenerator E one_ne_zero ()) = _ at h
    simpa [hz,divisionAddress,nsmul_eq_mul] using h
  have h₄ : IsUnit (4 : 𝔸f E) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
      (by norm_num : (4 : E) ≠ 0)).map (algebraMap E (𝔸f E))
  have eq : algebraMap E (𝔸f E) ((4 : E)⁻¹) = -y () := by
    apply h₄.mul_right_inj.mp
    rw [← map_ofNat (algebraMap E (𝔸f E)) 4,← map_mul,mul_inv_cancel₀ (by norm_num),map_one,
      map_ofNat]
    linear_combination -h'
  have hin : IsIntegral ℤ ((4 : ℚ)⁻¹) := by
    apply (_root_.isIntegral_algebraMap_iff (A := ℚ) (B := E)).mp
    rw [map_inv₀,map_ofNat,← algebraMap_mem_Ô,eq]
    exact neg_mem (hy ())
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hin
  have he : 4 * z = (1 : ℤ) := by
    change (z : ℚ) = (4 : ℚ)⁻¹ at hz
    exact_mod_cast (show (4 : ℚ) * z = 1 by rw [hz]; norm_num)
  omega

theorem absorbs_lattice (g : Unit → E) (hg : g () ≠ 0) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ v : Unit → E, finiteImage v ∈ stdLattice E Unit →
      ∃ a : 𝓞 E, (a : E) • g = N • v := by
  obtain ⟨N,hN,hm⟩ := exists_forall_mul_mem_Ô
    (fun _ : Unit => W.α.val * algebraMap E (𝔸f E) (g ())⁻¹)
  refine ⟨N,hN,fun v hv => ?_⟩
  let a := (N : E) * v () / g ()
  have hi : IsIntegral ℤ a := by
    apply algebraMap_mem_Ô.mp
    have he : algebraMap E (𝔸f E) a =
        (N * (W.α.val * algebraMap E (𝔸f E) (g ())⁻¹)) * finiteImage v () := by
      change algebraMap E (𝔸f E) a = _ * (W.α⁻¹.val * algebraMap E (𝔸f E) (v ()))
      rw [show a = (N : E) * v () * (g ())⁻¹ from div_eq_mul_inv ..,
        map_mul,map_mul,map_natCast]
      linear_combination -(N : 𝔸f E) * algebraMap E (𝔸f E) (v ()) *
        algebraMap E (𝔸f E) (g ())⁻¹ * W.α.val_inv
    rw [he]
    exact mul_mem (hm ()) (hv ())
  refine ⟨⟨a,hi⟩,?_⟩
  funext i
  cases i
  change a * g () = N • v ()
  rw [nsmul_eq_mul,div_mul_cancel₀ _ hg]

theorem generate (u : Unit → E) (hu : u ∈ idealLattice E Unit) :
    ∃ (N : ℕ) (hN : N ≠ 0) (a b : 𝓞 E),
      u = (a : E) • (N • divisionGenerator E hN) + (b : E) • divisionGenerator E one_ne_zero := by
  obtain ⟨N,hN,hm⟩ := absorbs_lattice (divisionGenerator E one_ne_zero) generator_ne
  let w := (N : E)⁻¹ • u
  have hw : N • w = u := by
    rw [← Nat.cast_smul_eq_nsmul E]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hN) _
  have hx : N • finiteImage w ∈ stdLattice E Unit := by
    rw [← map_nsmul,hw]; exact mem_idealLattice.mp hu
  obtain ⟨a,y,hy,he⟩ := address_scalar hN hx
  have hg : Approximates (divisionAddress E N) N (divisionGenerator E hN) :=
    (rational_approx (divisionAddress E N) hN).choose_spec
  have hw' : Approximates (finiteImage w) N w := ⟨0,zero_mem _,by simp⟩
  obtain ⟨z,hz,he'⟩ := address_approx a hy he hw' hg
  have hz' : finiteImage (w - (a : E) • divisionGenerator E hN) ∈ stdLattice E Unit := by
    rw [map_sub,he',add_sub_cancel_left]
    exact nsmul_mem hz _
  obtain ⟨b,hb⟩ := hm _ hz'
  refine ⟨N,hN,a,b,?_⟩
  rw [hb,smul_sub,hw,smul_comm N (a : E),add_sub_cancel]

end Colmez.Vacuum.WeilComparison
