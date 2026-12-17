import ColmezArithmetic.SeesawOriented
import ColmezArithmetic.SeesawFiniteProjection

/-!
# The mixed row denominators for the projected pair

The comparison away from the terminal prime is entrywise, with a
separate denominator on each row. An additive change of coordinates
recovers the uniform order bound on the quotient.
-/
noncomputable section
open New New.Space New.stdLattice Matrix Fintype
open scoped Classical
namespace Colmez.Seesaw.Orientation

variable {E m n : Type} [Field E] [CMType E] [Fintype m] [DecidableEq m]
    {𝔪 : Modulus E} (O : Orientation 𝔪 m) (g : Gf E m) (e : 𝔸f E)

def IntegralAway : Prop := ∀ i j, O.weight i * (1-e) * g.val.val i j ∈ Ô E

theorem away_denominator (h : O.IntegralAway g e) (q : AwayClass g e) (i : m) :
    O.weight i * awayRep g e q i ∈ Ô E := by
  change O.weight i * ((1-e) * ∑ j, g.val.val i j * q.out.val j) ∈ Ô E
  rw [← mul_assoc,Finset.mul_sum]
  exact (Ô E).sum_mem fun j _ ↦ by rw [← mul_assoc]; exact mul_mem (h i j) (q.out.prop j)

theorem finite_away (h : O.IntegralAway g e) : Finite (AwayClass g e) := by
  have hd (q : AwayClass g e) (i : m) :
      𝔪.generator.val * star (O.coord (awayRep g e q) i) ∈ Ô E := by
    simpa only [Pi.smul_apply, smul_eq_mul, star_mul', star_star] using
      star_mem_Ô (O.clears _ (O.away_denominator g e h q) i)
  let r := fun q i ↦ 𝔪.reduction ⟨_, hd q i⟩
  have hinj : Function.Injective r := by
    intro q k hqk
    apply awayRep_separate g e
    apply (O.integral _).mp
    rw [map_sub]
    intro i
    have hh := (reduction_displacement 𝔪 _ _ (hd q i) (hd k i)).mp (congrFun hqk i)
    simpa only [Pi.sub_apply, star_sub, star_star] using star_mem_Ô hh
  exact Finite.of_injective r hinj

variable [Fintype n]

omit [Fintype m] [DecidableEq m] in
theorem matrix_denominator (A : Matrix m n (𝔸f E)) (d : n → 𝔸f E)
    (hmatch : ∀ i j, ∃ u ∈ Ô E, O.weight i * A i j * (1-e) = u * d j)
    (x : n → 𝔸f E) (hx : ∀ j, d j * x j ∈ Ô E) (he : e • x = 0) (i : m) :
    O.weight i * (A *ᵥ x) i ∈ Ô E := by
  exact projection_denominator (Matrix.of (fun _ : Unit ↦ A i)) d (O.weight i) e
    (fun _ ↦ hmatch i) x hx he ()

variable {p : Type} [DecidableEq n] [Fintype p] [DecidableEq p]
    {s : n → ℤˣ} {s₀ : m → ℤˣ} {V : Space E n s} {W : Space E m s₀}
    [WeilData E] (D : V.Splitting W p) (C : Matrix p m (𝔸f E))
    {I : Type} [Fintype I] (a : I → m → 𝔸f E) {A : Type*} [AddCommGroup A] [Module ℂ A]

set_option maxHeartbeats 800000 in
theorem finite_cost (hB : IsIntMatrix (Ô E) (frameLift D g C))
    (τ : n → 𝔸f E) (hτ : (frameLift D g C)ᴴ *ᵥ τ = 0)
    (z : (m → 𝔪.ResidueRing) → m → Ô E) (hz : ∀ t, 𝔪.reduction ∘ z t = t)
    (he : e ∈ Ô E) (hidem : e * e = e) (hstar : star e = e) (hea : ∀ i, e • a i = a i)
    (hr : ∀ i, g⁻¹.val.val *ᵥ a i ∈ stdLattice E m)
    (hrep : ∀ w ∈ stdLattice E m, ∃! i, e • (g.val.val *ᵥ w) - a i ∈ stdLattice E m)
    (haway : O.IntegralAway g e) (d : n → 𝔸f E)
    (hmatch : ∀ i j, ∃ u ∈ Ô E,
      O.weight i * neighbourMatrix D g C i j * (1-e) = u * d j)
    (L : 𝒮 W →ₗ[ℂ] A) :
    ∃ c ≠ (0 : ℂ), ∀ x : n → 𝔸f E, (∀ j, d j * x j ∈ Ô E) → e • x = 0 →
    ∃ b : (m → 𝔪.ResidueRing) → ℂ,
      (∀ t, IsIntegral ℤ ((card 𝔪.ResidueRing : ℂ)^card m * b t)) ∧
      (∀ σ : ℂ →+* ℂ, ∑ t, ‖σ (b t)‖ ≤ 1) ∧
      L (translatedProjection D τ (V.finHeisenbergOp x V.vacElem)) =
        c • ∑ t, b t • L (vacuumGlue W a (W.finHeisenbergOp (O.shift z t) W.vacElem)) := by
  let := O.finite_away g e haway
  let := Fintype.ofFinite (AwayClass g e)
  let γ := (D.exists_isAdapted_and_frame_eq 1).choose
  obtain ⟨c,hc,hf⟩ := neighbour_zeroTerm_sum D g C
    (fun r : I × AwayClass g e ↦ a r.1 + awayRep g e r.2)
    (D.exists_isAdapted_and_frame_eq 1).choose_spec.1 hB
    (combined_mem g e a he hr) (combined_unique g e a he hidem hea hrep)
  refine ⟨c * (card (AwayClass g e) : ℂ),mul_ne_zero hc (Nat.cast_ne_zero.mpr card_ne_zero),?_⟩
  intro x hx hex
  have hdis (i k) : star (awayRep g e i) ⬝ᵥ a k = 0 := by
    rw [star_dotProduct,support_orthogonal hstar (hea k) (awayRep_off g e hidem i),star_zero]
  apply O.projection_cost z hz W a (awayRep g e) (O.away_denominator g e haway)
    (awayRep_add g e) (awayRep_separate g e) hdis c _ hf L
  change L (adaptedProjection D γ (V.finHeisenbergOp τ (V.finHeisenbergOp x V.vacElem))) = 0 ∨ _
  rcases projected_string_translate D g C γ hB τ hτ x with hzero | ⟨ξ, hξ, hξx⟩
  · exact Or.inl (by rw [hzero,map_zero])
  refine Or.inr ⟨ξ,neighbourMatrix D g C *ᵥ x,hξ,O.matrix_denominator e _ d hmatch x hx hex,?_,?_⟩
  · intro k
    apply support_orthogonal hstar (hea k)
    rw [← mulVec_smul,hex,mulVec_zero]
  · change L (adaptedProjection D γ (V.finHeisenbergOp τ (V.finHeisenbergOp x V.vacElem))) = _
    rw [hξx,map_smul]

end Colmez.Seesaw.Orientation
