import ColmezArithmetic.SeparationVacuumEndomorphism

/-!
# One generator for the marked division classes

In the finite coordinates fixed by the Weil datum, take the
generator with address 1/N. Every address of denominator N agrees
with an integral CM multiple of it modulo 4N. The same multiplier
works in the conjugate coordinates.
-/
noncomputable section
open New New.stdLattice NumberField
open scoped Classical
namespace Colmez.Vacuum

def divisionAddress (E : Type) [Field E] [NumberField E] (N : ℕ) : Unit → 𝔸f E :=
  (N : E)⁻¹ • (1 : Unit → 𝔸f E)

variable {E : Type} [Field E] [CMType E] {N : ℕ}

theorem address_clear (hN : N ≠ 0) : N • divisionAddress E N = 1 := by
  rw [divisionAddress,← Nat.cast_smul_eq_nsmul E,smul_inv_smul₀ (Nat.cast_ne_zero.mpr hN)]

theorem address_scalar {x : Unit → 𝔸f E} (hN : N ≠ 0) (h : N • x ∈ stdLattice E Unit) :
    ∃ (a : 𝓞 E) (y : Unit → 𝔸f E), y ∈ stdLattice E Unit ∧
      x = (a : E) • divisionAddress E N + (4 * N) • y := by
  let m := N * (4*N)
  have hm : (m : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold m; positivity)
  let w : Ô E := ⟨(N • x) (),h ()⟩
  obtain ⟨a,d,hd⟩ := exists_dvd_algebraMap_sub hm w
  rw [map_natCast] at hd
  have he : algebraMap E (𝔸f E) a - (N • x) () = (m : 𝔸f E) * d.val := by
    simpa only [Subring.coe_mul,Subring.coe_natCast,coe_algebraMap_Ô] using!
      congrArg (fun z : Ô E => z.val) hd
  refine ⟨a,fun _ => -d.val,fun _ => neg_mem d.property,?_⟩
  apply (smul_right_injective (Unit → 𝔸f E) (Nat.cast_ne_zero (R := E) |>.mpr hN))
  simp only [Nat.cast_smul_eq_nsmul]
  rw [smul_add,smul_comm N (a : E),address_clear hN,← mul_smul]
  funext i
  cases i
  change (N • x) () = (a : E) • (1 : 𝔸f E) + m • (-d.val)
  rw [Algebra.smul_def (a : E),mul_one,nsmul_eq_mul m (-d.val)]
  linear_combination -he

variable [WeilData E]

theorem address_approx {x y : Unit → 𝔸f E} (a : 𝓞 E) (hy : y ∈ stdLattice E Unit)
    (he : x = (a : E) • divisionAddress E N + (4*N) • y) {u g : Unit → E}
    (hu : Approximates x N u) (hg : Approximates (divisionAddress E N) N g) :
    Approximates (finiteImage ((a : E) • g)) N u := by
  obtain ⟨z,hz,hu⟩ := hu
  obtain ⟨v,hv,hg⟩ := hg
  have hav : (a : E) • v ∈ stdLattice E Unit := by
    intro i
    rw [Pi.smul_apply,Algebra.smul_def]
    exact mul_mem (algebraMap_mem_Ô.mpr a.prop) (hv i)
  refine ⟨y + z - (a : E) • v,sub_mem (add_mem hy hz) hav,?_⟩
  rw [hu,he,map_smul,hg,smul_add,smul_sub,smul_add,smul_comm (a : E) (4*N)]
  abel

theorem half_congruent (hN : N ≠ 0) {u v : Unit → E} (h : Approximates (finiteImage v) N u) :
    halfPoint N u - halfPoint N v ∈ realLattice E Unit := by
  obtain ⟨y,hy,he⟩ := h
  let m := 4*N
  have hm : (m : E) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold m; positivity)
  refine mem_realLattice.mpr ⟨(m : E)⁻¹ • (v - u),?_,?_⟩
  · rw [mem_idealLattice,map_smul,map_sub,he,sub_add_cancel_left]
    change (m : E)⁻¹ • -(m • y) ∈ stdLattice E Unit
    rw [smul_neg,← Nat.cast_smul_eq_nsmul E,inv_smul_smul₀ hm]
    exact neg_mem hy
  · funext i
    simp only [halfPoint,realImage_apply,Pi.smul_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul,
      map_mul,map_sub,map_neg,map_inv₀,map_natCast,m]
    ring

theorem half_diagonal (a : 𝓞 E) (g : Unit → E) :
    halfPoint N ((a : E) • g) = diagonal a (halfPoint N g) := by
  funext i
  simp only [halfPoint,diagonal_apply,realImage_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
    map_mul,map_neg]
  ring

end Colmez.Vacuum
