import ColmezArithmetic.GoodResidueLift
import ColmezArithmetic.GoodTeichLimit

/-!
# Simultaneous approximation by powers of one algebraic integer
-/

noncomputable section
namespace Colmez.Local.Good

open New NumberField IsLocalRing Filter Topology
open scoped Classical

attribute [local instance] periodPrime
variable {E I : Type} [Field E] [NumberField E] [Fintype I]
    (p : Nat.Primes) (φ : I → E →+* PadicAlgCl p.val) (i : I)

/-- Simultaneous Teichmüller approximation. A single algebraic
integer is chosen by the Chinese remainder theorem. Its successive
q-power iterates approach the prescribed primitive character at
all embeddings at this place, and zero at all other places. -/
theorem approximate_unit {d : ℕ} (hd : d = (placeOfEmb (φ i)).asIdeal.inertiaDeg ℤ)
    (hd₀ : 0 < d) {ζ : ℂ_[p.val]} (hζ : IsPrimitiveRoot ζ (p.val ^ d - 1))
    (u : I → ℂ_[p.val])
    (hon : ∀ (j : I) (t : Fin d), (∀ z : 𝓞 E,
        reductionAt p (φ j) z = reductionAt p (φ i) z ^ (p.val ^ t.val)) →
      u j = ζ ^ (p.val ^ t.val))
    (hoff : ∀ j, placeOfEmb (φ j) ≠ placeOfEmb (φ i) → u j = 0) :
    ∃ a : 𝓞 E, Tendsto (fun n : ℕ => fun j =>
      (integralAt p (φ j) (a ^ ((p.val ^ d) ^ n)) : ℂ_[p.val])) atTop (𝓝 u) := by
  subst d
  let q := p.val ^ (placeOfEmb (φ i)).asIdeal.inertiaDeg ℤ
  have hq : 1 < q := one_lt_pow₀ p.property.one_lt hd₀.ne'
  have hq' : p.val ∣ q := dvd_pow_self _ hd₀.ne'
  let y : valRingCp p.val :=
    ⟨ζ,mem_valRingCp.mpr (root_norm (Nat.sub_pos_of_lt hq) hζ.pow_eq_one).le⟩
  have hy : y ^ q = y := Subtype.ext (root_fixed hq hζ.pow_eq_one)
  obtain ⟨b,hb⟩ := liftTeich_value p (φ i) hy
  obtain ⟨a,ha,ha'⟩ := simultaneous_lift (fun j => placeOfEmb (φ j)) i b
  have hv := ((reductionAt_eq p (φ i) a b).mpr ha).trans hb
  refine ⟨a,tendsto_pi_nhds.mpr (fun j => ?_)⟩
  simp only [map_pow,Subring.coe_pow]
  by_cases hw : placeOfEmb (φ j) = placeOfEmb (φ i)
  · obtain ⟨t,ht⟩ := place_frobenius p (φ i) hw
    rw [hon j t ht]
    have he : residue (valRingCp p.val) (integralAt p (φ j) a) =
        residue (valRingCp p.val) (y ^ (p.val ^ t.val)) := by
      rw [map_pow,← hv]
      exact ht a
    have hy' : ((↑(y ^ (p.val ^ t.val)) : ℂ_[p.val])) ^ (q - 1) = 1 := by
      rw [Subring.coe_pow,← pow_mul,mul_comm,pow_mul]
      exact (congrArg (fun z => z ^ (p.val ^ t.val)) hζ.pow_eq_one).trans (one_pow _)
    exact teich_limit hq' hq he hy'
  rw [hoff j hw]
  have h₀ : ‖(integralAt p (φ j) a : ℂ_[p.val])‖ < 1 := by
    change ‖(φ j a : ℂ_[p.val])‖ < 1
    rw [PadicComplex.norm_extends]
    exact (mem_placeOfEmb (φ j) _).mp (ha' j hw)
  exact teich_zero_limit hq h₀

end Colmez.Local.Good
