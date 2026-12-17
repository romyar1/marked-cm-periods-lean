import Lib.Weil.Lift

/-!
# The common normalization of the transposed theta lifts

Both arrows are scaled by the same index. We transfer the pairing through
the chain, and read off automorphy, rapid decay and the integral formula
for every transposed test from the arrow hypotheses. In an application
to the seesaw row, take the spaces, characters and data from `StageRow`.
-/

noncomputable section

open New New.Space MeasureTheory

namespace Colmez.Seesaw

section Single

variable {E ι ι' : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] {ε : ι → ℤˣ} {ε' : ι' → ℤˣ}
    {V : Space E ι ε} {V' : Space E ι' ε'}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {K : ThetaKernel X V V'} {e e₀ : GInf E ε → ℂ} {e' e₀' : GInf E ε' → ℂ} {Φ : X}

/-- The same scalar occurs on the swapped arrow since this is the
bilinear integral against a conjugate-type test. -/
theorem normalized_swap (I : ℂ) (hu : IsArrow K e e' Φ) (hd : IsArrow K.swap e₀' e₀ Φ)
    (f : V.Form e) (z : V'.Form e₀') :
    (∫ h, z h * (I • formLift K e e' Φ f : V'.Form e') h ∂V'.quotMeasure) =
      ∫ g, (I • formLift K.swap e₀' e₀ Φ z : V.Form e₀) g * f g ∂V.quotMeasure := by
  change (∫ h, z h * (I * formLift K e e' Φ f h) ∂V'.quotMeasure) =
    ∫ g, I * formLift K.swap e₀' e₀ Φ z g * f g ∂V.quotMeasure
  simp_rw [mul_left_comm (z _) I, mul_assoc I (formLift K.swap e₀' e₀ Φ z _), mul_comm
    (formLift K.swap e₀' e₀ Φ z _) (f _)]
  rw [integral_const_mul, integral_const_mul, hu.integral_mul_formLift_swap hd]

end Single

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {ι : ℕ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    {ε : ∀ i, ι i → ℤˣ} (V : ∀ i, Space E (ι i) (ε i))
    (α : ℕ → ∀ n : Type, [Fintype n] → AutChar E)
    (Φ : ∀ i, 𝒮 ((V i).hom (V (i+1)))) (I : ℕ → ℂ)
    (e e₀ : ∀ i, GInf E (ε i) → ℂ)

/-- The pair kernel of an arrow, using the splitting character at each
of the two ranks. -/
abbrev rowKernel (i : ℕ) :=
  pairThetaKer (V i) (V (i+1)) (α i (ι i)) (α i (ι (i+1)))

/-- All analytic test inputs of the adelic descent are provided by the
swapped arrows. In particular their rapid decay is a consequence of
the arrow law and is used before each unfolding. -/
theorem transpose_tests {m : ℕ}
    (hd : ∀ i < m, IsArrow (rowKernel V α i).swap (e₀ (i+1)) (e₀ i) (Φ i))
    (z : ∀ i, (V i).Form (e₀ i))
    (hz : ∀ i < m, z i = I i •
      formLift (rowKernel V α i).swap (e₀ (i+1)) (e₀ i) (Φ i) (z (i+1))) :
    ∀ i < m, (V (i+1)).IsAutomorphic (z (i+1)) ∧ (V (i+1)).IsRapid (z (i+1)) ∧
      ∀ g, z i g = I i * ∫ h, θ ((V i).hom (V (i+1)))
        (twistedPairWeil (α i) (g, h) (Φ i)) * z (i+1) h ∂(V (i+1)).quotMeasure := by
  intro i hi
  obtain ⟨haut, hrapid⟩ := (hd i hi (z (i+1))).1
  refine ⟨haut, hrapid, fun g ↦ ?_⟩
  rw [hz i hi]
  exact congrArg (I i * ·) (congrFun ((hd i hi).coe_formLift (z (i+1))) g)

/-- Moving each normalized lift to the test preserves the pairing from
the terminal space down to the source. -/
theorem transpose_chain {m : ℕ}
    (hu : ∀ i < m, IsArrow (rowKernel V α i) (e i) (e (i+1)) (Φ i))
    (hd : ∀ i < m, IsArrow (rowKernel V α i).swap (e₀ (i+1)) (e₀ i) (Φ i))
    (f : ∀ i, (V i).Form (e i)) (z : ∀ i, (V i).Form (e₀ i))
    (hf : ∀ i < m, f (i+1) = I i •
      formLift (rowKernel V α i) (e i) (e (i+1)) (Φ i) (f i))
    (hz : ∀ i < m, z i = I i •
      formLift (rowKernel V α i).swap (e₀ (i+1)) (e₀ i) (Φ i) (z (i+1))) :
    (∫ g, z m g * f m g ∂(V m).quotMeasure) = ∫ g, z 0 g * f 0 g ∂(V 0).quotMeasure := by
  suffices ∀ j ≤ m, (∫ g, z j g * f j g ∂(V j).quotMeasure) =
      ∫ g, z 0 g * f 0 g ∂(V 0).quotMeasure from this m le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    refine Eq.trans ?_ (ih (Nat.le_of_succ_le hj))
    rw [hf j hj, hz j hj]
    exact normalized_swap (I j) (hu j hj) (hd j hj) (f j) (z (j+1))

/-- The forward chain, including the normalization at every step. -/
def forwardForms (f₀ : (V 0).Form (e 0)) : ∀ i, (V i).Form (e i)
  | 0 => f₀
  | i+1 => I i • formLift (rowKernel V α i) (e i) (e (i+1)) (Φ i) (forwardForms f₀ i)

/-- Construct the backward trajectory by placing the terminal test and
descending along each swapped lift. No surjectivity of an arrow is needed. -/
theorem exists_transposed_forms (m : ℕ) (x : (V m).Form (e₀ m)) :
    ∃ z : ∀ i, (V i).Form (e₀ i), z m = x ∧ ∀ i < m, z i = I i •
      formLift (rowKernel V α i).swap (e₀ (i+1)) (e₀ i) (Φ i) (z (i+1)) := by
  induction m with
  | zero =>
    exact ⟨Function.update 0 0 x, Function.update_self .., fun _ h ↦ False.elim (by omega)⟩
  | succ m ih =>
    obtain ⟨z, hm, hz⟩ := ih (I m •
      formLift (rowKernel V α m).swap (e₀ (m+1)) (e₀ m) (Φ m) x)
    refine ⟨Function.update z (m+1) x, Function.update_self .., ?_⟩
    intro i hi
    rw [Function.update_of_ne hi.ne]
    by_cases h : i = m
    · subst i
      rwa [Function.update_self]
    · rw [Function.update_of_ne (by omega : i+1 ≠ m+1)]
      exact hz i (by omega)

/-- For each terminal test there is one trajectory of transposed tests
which computes the pairing for every source. The analytic hypotheses
and integral recursions are obtained along with the trajectory. -/
theorem terminal_test {m : ℕ}
    (hu : ∀ i < m, IsArrow (rowKernel V α i) (e i) (e (i+1)) (Φ i))
    (hd : ∀ i < m, IsArrow (rowKernel V α i).swap (e₀ (i+1)) (e₀ i) (Φ i))
    (x : (V m).Form (e₀ m)) :
    ∃ z : ∀ i, (V i).Form (e₀ i), z m = x ∧
      (∀ i < m, (V (i+1)).IsAutomorphic (z (i+1)) ∧ (V (i+1)).IsRapid (z (i+1)) ∧
        ∀ g, z i g = I i * ∫ h, θ ((V i).hom (V (i+1)))
          (twistedPairWeil (α i) (g, h) (Φ i)) * z (i+1) h ∂(V (i+1)).quotMeasure) ∧
      ∀ f₀ : (V 0).Form (e 0),
        (∫ g, x g * forwardForms V α Φ I e f₀ m g ∂(V m).quotMeasure) =
          ∫ g, z 0 g * f₀ g ∂(V 0).quotMeasure := by
  obtain ⟨z, hm, hz⟩ := exists_transposed_forms V α Φ I e₀ m x
  refine ⟨z, hm, transpose_tests V α Φ I e₀ hd z hz, ?_⟩
  intro f₀
  rw [← hm]
  exact transpose_chain V α Φ I e e₀ hu hd (forwardForms V α Φ I e f₀) z (fun _ _ ↦ rfl) hz

/-- If the source end of a datum is fixed by a level, the entire
transposed test at this step has that level. -/
theorem transposed_hasLevel (i : ℕ) (K : Subgroup (Gf E (ι i)))
    (hfix : ∀ u ∈ K, twistedPairWeil (α i) ((1, u), 1) (Φ i) = Φ i)
    (z : G E (ε i) → ℂ) (z' : G E (ε (i+1)) → ℂ)
    (htr : ∀ g, z g = I i * ∫ h, θ ((V i).hom (V (i+1)))
      (twistedPairWeil (α i) (g, h) (Φ i)) * z' h ∂(V (i+1)).quotMeasure) :
    HasLevel z K := by
  intro u hu g
  rw [htr, htr]
  refine congrArg (I i * ·) (integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_))
  have he : (g * (1, u), h) = (g, h) * ((1, u), 1) := by simp
  dsimp only
  rw [he, map_mul, mul_apply_eq_comp, hfix u hu]

end Colmez.Seesaw
