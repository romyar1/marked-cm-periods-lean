import ColmezArithmetic.SeparationExit

/-!
# Counting the residue fibre

The inertia orbit map has all fibres of the same size, the order of
the stabilizer of the mark. This makes the exit count over distinct
lifts equal to the average over the inertia coset.
-/

noncomputable section
open New NumberField Finset MulAction
open scoped Classical Pointwise
namespace Colmez
local instance (p : Nat.Primes) : Fact (Nat.Prime p.val) := ⟨p.property⟩

section Orbit
variable {H X : Type} [Group H] [Fintype H] [MulAction H X]
    (τ : X) (e : Equiv.Perm X) (t : Finset X) (ht : ∀ x, x ∈ t ↔ ∃ g : H, e (g • τ) = x)

include ht in
private theorem orbit_fiber_card {x : X} (hx : x ∈ t) :
    (univ.filter fun i : H => e (i • τ) = x).card = Fintype.card (stabilizer H τ) := by
  obtain ⟨g, rfl⟩ := (ht x).mp hx
  symm
  rw [← card_univ]
  refine card_bij (fun i _ => g * i.val) (fun i _ => mem_filter.mpr ⟨mem_univ _, ?_⟩)
    (fun _ _ _ _ he => Subtype.ext (mul_left_cancel he)) ?_
  · rw [mul_smul, mem_stabilizer_iff.mp i.property]
  · intro j hj
    have he : j • τ = g • τ := e.injective (mem_filter.mp hj).2
    have hm : g⁻¹ * j ∈ stabilizer H τ := by rw [mem_stabilizer_iff, mul_smul, he, inv_smul_smul]
    exact ⟨⟨_, hm⟩, mem_univ _, mul_inv_cancel_left _ _⟩

include ht in
theorem orbit_count :
    t.card * Fintype.card (stabilizer H τ) = Fintype.card H := by
  have hm (i : H) (_ : i ∈ univ) : e (i • τ) ∈ t := (ht _).mpr ⟨i, rfl⟩
  have h := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, card_univ] at h
  rw [← h]
  exact (by simpa only [sum_const, smul_eq_mul] using
    (sum_congr (s₁ := t) rfl (fun x hx => (orbit_fiber_card τ e t ht hx).symm)))

include ht in
theorem orbit_fraction (S : Set X) :
    ((t.filter (· ∉ S)).card : ℝ) / t.card =
      (Fintype.card H : ℝ)⁻¹ * ∑ i : H, if e (i • τ) ∈ S then 0 else 1 := by
  have hm (i : H) (_ : i ∈ univ) : e (i • τ) ∈ t := (ht _).mpr ⟨i, rfl⟩
  let f : X → ℝ := fun x => if x ∈ S then 0 else 1
  have he (x : X) (hx : x ∈ t) :
      (∑ i : H with e (i • τ) = x, f (e (i • τ))) =
        Fintype.card (stabilizer H τ) * f x := by
    rw [← orbit_fiber_card τ e t ht hx, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
  have hsum : (∑ i : H, f (e (i • τ))) =
      Fintype.card (stabilizer H τ) * ((t.filter (· ∉ S)).card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to hm, sum_congr rfl he, ← mul_sum]
    congr 1
    simpa [f] using (sum_boole (R := ℝ) (fun x => x ∉ S) t)
  have hpos : 0 < t.card := card_pos.mpr ⟨_, (ht _).mpr ⟨1, rfl⟩⟩
  change _ = _ * ∑ i : H, f (e (i • τ))
  rw [hsum, ← orbit_count τ e t ht, Nat.cast_mul]
  have hb : (0 : ℝ) < Fintype.card (stabilizer H τ) := by positivity
  field_simp

end Orbit

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [IsGalois ℚ K] {p : Nat.Primes}
local notation "G" => (K ≃ₐ[ℚ] K)
local notation "X" => (E →ₐ[ℚ] K)

theorem PrimeLift.orbit_iff (v : PrimeLift K p.val) (τ : X)
    (ι : K →+* PadicAlgCl p.val) (s : G) (hs : s • v.ideal = (placeOfEmb ι).asIdeal) (h : ℕ) :
    ∀ ρ : X, ρ ∈ residueFiber τ p ι h ↔ ∃ i : v.ideal.inertia G,
      MulAction.toPerm (s * v.frob ^ h) (i • (s⁻¹ • τ)) = ρ := by
  intro ρ
  rw [v.mem_residueFiber_iff τ ρ ι s hs]
  refine exists_congr fun i => ?_
  rfl

/-- The count over distinct lifts equals the full inertia average. -/
theorem PrimeLift.residueExit_eq (v : PrimeLift K p.val) (S : Set X) (τ : X)
    (ι : K →+* PadicAlgCl p.val) (s : G) (hs : s • v.ideal = (placeOfEmb ι).asIdeal) (h : ℕ) :
    residueExit S τ p ι h = exitFraction S τ (v.ideal.inertia G) (v.frob ^ h) s := by
  have hh := orbit_fraction _ _ _ (v.orbit_iff τ ι s hs h) S
  rw [residueExit, hh, exitFraction]
  congr 1

end Colmez
