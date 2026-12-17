import Lib.Weil.Construction.MarkedFockTangent
import Lib.Weil.DualPair.GaloisLawTo
import Colmez.ArchRows
import ColmezArithmetic.Tangent

/-!
# CM directions and the phase of a moved jet (§7)

The Axiom Math Weil space is used throughout. For the geometric transport
it suffices to identify the jets on the signed translates of one vacuum
and to give the semilinear map intertwining the finite translations.
-/

noncomputable section
namespace Colmez.Arch

open New New.Space New.stdLattice NumberField Matrix Finset
open scoped Classical Real

section Direction

variable {E : Type} [Field E] [CMType E]

/-- Inverse differentiation of any collection of marked eigenvectors
is diagonal in the Fock coordinates. Distinct places are separated by
integral elements, as in the primitive marked chart lemma. -/
theorem diagonal_tangents {V : Type*} [AddCommGroup V] [Module ℂ V]
    (D : (InfinitePlace E × Unit → ℂ) ≃ₗ[ℂ] V) (v : InfinitePlace E → V)
    (hv : ∀ i, v i ≠ 0)
    (heig : ∀ i (a : 𝓞 E), fockCMAction a (D.symm (v i)) = Φ i a.val • D.symm (v i)) :
    ∃ s : InfinitePlace E → ℂ, (∀ i, s i ≠ 0) ∧
      (∀ i, D.symm (v i) = Pi.single (i, ()) (s i)) ∧
      ∀ z : InfinitePlace E → ℂ,
        D.symm (∑ i, z i • v i) = fun p => z p.1 * s p.1 := by
  let s := fun i => D.symm (v i) (i, ())
  have hs (i) : D.symm (v i) = Pi.single (i, ()) (s i) :=
    (fockCMAction_eigen_iff i _).mp (heig i)
  refine ⟨s, fun i hi => hv i (D.symm.injective ?_), hs, ?_⟩
  · rw [hs, hi, Pi.single_zero, map_zero]
  intro z
  rw [map_sum]
  funext ⟨j, ⟨⟩⟩
  simp only [Finset.sum_apply, map_smul, hs, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

end Direction

section Jets

variable {E E' n : Type} [Field E] [CMType E] [WeilData E]
  [Field E'] [CMType E'] [WeilData E'] [Fintype n] [DecidableEq n] {ε : n → ℤˣ}
  {V : Space E n ε} {V' : Space E' n ε} {σ : ℂ →+* ℂ}
  {e : InfinitePlace E ≃ InfinitePlace E'} {s : InfinitePlace E → ℂ}
  {s' : InfinitePlace E' → ℂ} {β : 𝔸f E →+ 𝔸f E'} {Λ : 𝒮 V →ₛₗ[σ] 𝒮 V'}

unseal New.Space.finitePart in
/-- The geometric jet identity is needed only on the spanning translates.
In particular it is independent of the finite unitary move to be bounded. -/
theorem conjugation_of_translates (ht : V.ScalesTranslationsTo V' σ β Λ)
    (hj : ∀ x : n → 𝔸f E, IsJetConjugateToPi σ e s s'
      (V.finHeisenbergOp x V.vacElem) (Λ (V.finHeisenbergOp x V.vacElem))) :
    V.IsJetConjugationToPi V' σ e s s' β Λ := by
  refine ⟨ht, fun f hf => ?_⟩
  refine Submodule.span_induction (p := fun g _ => IsJetConjugateToPi σ e s s' g (Λ g))
    ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨x, rfl⟩
    exact hj x
  · simp only [IsJetConjugateToPi, map_zero]
  · intro x y _ _ hx hy
    simp only [IsJetConjugateToPi, map_add] at hx hy ⊢
    rw [hx, hy]
  · intro a x _ hx
    unfold IsJetConjugateToPi at hx ⊢
    rw [map_smulₛₗ Λ, map_smul (V.jetSeriesPi s), map_smul (V'.jetSeriesPi s'),
      MvPowerSeries.smul_eq_C_mul, map_mul,
      MvPowerSeries.map_C, hx, MvPowerSeries.smul_eq_C_mul, map_mul, MvPowerSeries.rename_C]

/-- The same scalar relates all coefficients, even if the external
displacement is not integral. Its semicharacter is transported explicitly. -/
theorem moved_jet_phase (h : V.IsJetConjugationToPi V' σ e s s' β Λ)
    (hβ : ∀ x ∈ stdLattice E n, β ∘ x ∈ stdLattice E' n)
    (hsurj : ∀ y ∈ stdLattice E' n, ∃ x ∈ stdLattice E n, β ∘ x = y)
    (hrefl : ∀ x : n → 𝔸f E, β ∘ x ∈ stdLattice E' n → x ∈ stdLattice E n)
    {g : Gf E n} {g' : Gf E' n}
    (hg : ∀ x : n → 𝔸f E, β ∘ (g.val.val *ᵥ x) = g'.val.val *ᵥ (β ∘ x))
    {f : 𝒮 V} (hf : f ∈ V.finitePart) (x : n → 𝔸f E) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ IsJetConjugateToPi σ e s s'
      (V.finHeisenbergOp x (V.ω (1, g) f))
      (z • V'.ϱ (finVec (β ∘ x)) (V'.ω (1, g') (Λ f))) := by
  have hu := norm_multiplierRatioTo hβ hsurj hrefl hg σ
  have hq := (σ.toMonoidHom.isOfFinOrder (isOfFinOrder_semichar x)).norm_eq_one
  refine ⟨σ (semichar x) * multiplierRatioTo σ g g', ?_, ?_⟩
  · rw [norm_mul, hu, mul_one]
    exact hq
  have hc := h.isJetConjugate _ (finHeisenbergOp_mem_finitePart x (omega_mem_finitePart g hf))
  rw [h.scalesTranslations.map_finHeisenbergOp (omega_mem_finitePart g hf),
    h.scalesTranslations.map_omega hβ hsurj hrefl hg hf, map_smul, smul_smul] at hc
  exact hc

end Jets

open New.Arakelov Module

/-- Use the arithmetic tangent-length theorem to replace the mean Fock
scale by the marked component height, including the level multiplier. -/
theorem mean_tangent {E K I : Type} [Field E] [Field K] [NumberField E]
    [NumberField K] [Algebra E K] (t t' : (K →+* ℂ) → I → ℂ) (i : I)
    (ht : ∀ σ, t σ i ≠ 0) (ht' : ∀ σ, t' σ i ≠ 0)
    (A : Ideal (𝓞 E)) (u : 𝓞 K) (hu : u ≠ 0) (q : ℕ)
    (ha : A.absNorm = q ^ 2)
    (he : Ideal.span {u} = A.map (algebraMap (𝓞 E) (𝓞 K)))
    (s : (K →+* ℂ) → ℂ) (hs : ∀ σ, ‖s σ‖ ^ 2 = ‖t σ i‖ * ‖t' σ i‖ * ‖σ u‖)
    (M : ℝ) :
    mean (fun σ => Real.log M + Real.log (‖s σ‖ ^ 2)) =
      Real.log M + (2 * hodgeMarkedHeight K t t' i + 2 * Real.log q / finrank ℚ E) := by
  have heq (σ) : Real.pi * (‖s σ‖ ^ 2 / Real.pi) = ‖t σ i‖ * ‖t' σ i‖ * ‖σ u‖ := by
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, hs]
  have h := tangent_length t t' i ht ht' A u hu q ha he
    (fun σ => ‖s σ‖ ^ 2 / Real.pi) heq
  rw [mean_add, mean_const, mean, Embeddings.card]
  simp only [mul_div_cancel₀ _ Real.pi_ne_zero] at h
  rw [h]

end Colmez.Arch
